module

public import TopComb.RainbowRado.Cuts
public import TopComb.RainbowRado.Classification

/-! # The rainbow flow characterization (arXiv:1404.1537, Corollary 1.7) -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset Matrix

variable {V E : Type*} [Fintype E]

/-- Single-column deletion detects whether a kernel vector can be nonzero
at a given coordinate. -/
theorem single_rest (A : Matrix V E ℚ) (i : E) :
    A.col i ∈ rest A i i ↔ ∃ x, A *ᵥ x = 0 ∧ x i ≠ 0 := by
  classical
  rw [rest_iff]
  constructor
  · rintro ⟨x, hx, hi, -⟩
    exact ⟨Pi.single i 1 - x, by simp [mulVec_sub, hx, hi]⟩
  · rintro ⟨x, hx, hi⟩
    exact ⟨Pi.single i 1 - (x i)⁻¹ • x, by simp [mulVec_sub, mulVec_smul, hx, hi]⟩

theorem nowhere_zero (A : Matrix V E ℚ) (h : ∀ i, A.col i ∈ rest A i i) :
    ∃ x : E → ℚ, A *ᵥ x = 0 ∧ ∀ i, x i ≠ 0 := by
  let f : E → Module.Dual ℚ (E → ℚ) := fun i => LinearMap.proj i
  exact Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (LinearMap.ker A.mulVecLin) f (fun i => (single_rest A i).mp (h i))

variable [DecidableEq V] (u v : E → V)

/-- Positive integral kernel vectors are exactly positive flows satisfying
Kirchhoff's law at every vertex. -/
theorem kirchhoff (x : E → ℕ) :
    Positive (incidence u v) x ↔ (∀ e, 0 < x e) ∧
      ∀ w, ∑ e with u e = w, x e = ∑ e with v e = w, x e := by
  unfold Positive
  rw [funext_iff]
  refine and_congr_right fun _ => forall_congr' fun w => ?_
  simp only [incidence, mulVec, dotProduct, of_apply, Pi.single_apply, Pi.zero_apply, sub_mul,
    sum_sub_distrib, sub_eq_zero, ite_mul, one_mul, zero_mul, ← sum_filter, eq_comm (a := w)]
  norm_cast

/-- Reverse edges with negative signed flow and clear denominators. -/
theorem orient_positive (q : E → ℚ) (hq : incidence u v *ᵥ q = 0) (hn : ∀ e, q e ≠ 0) :
    ∃ a b, Orients u v a b ∧ ∃ x, Positive (incidence a b) x := by
  let a := fun e => if 0 < q e then u e else v e
  let b := fun e => if 0 < q e then v e else u e
  have ho : Orients u v a b := by
    intro e
    by_cases h : 0 < q e <;> simp [a, b, h]
  have hm : incidence a b *ᵥ (fun e => |q e|) = 0 := by
    rw [← hq, col_sum, col_sum]
    apply sum_congr rfl
    intro e _
    ext w
    rcases lt_or_gt_of_ne (hn e) with h | h
    · simp [incidence, Function.swap, a, b, h.not_gt, abs_of_neg h]
      ring
    · simp [incidence, Function.swap, a, b, h, abs_of_pos h]
  obtain ⟨d, x, -, hx, heq⟩ := clear_positive (fun e => abs_pos.mpr (hn e))
  refine ⟨a, b, ho, x, hx, ?_⟩
  rw [heq, mulVec_smul, hm, smul_zero]

/-- Corollary 1.7 of arXiv:1404.1537. The orientation is fixed independently
of the interval, the number of colors and the coloring. -/
theorem rainbow_flow [Fintype V] :
    ThreeEdge u v ↔ ∃ a b, Orients u v a b ∧ Robust (incidence a b) := by
  have hs {a b} (ho : Orients u v a b) : ThreeEdge u v ↔ ThreeEdge a b := by
    unfold ThreeEdge
    simp_rw [cut_orient u v ho]
  constructor
  · intro h
    obtain ⟨q, hq, hn⟩ := nowhere_zero (incidence u v)
      (fun i => (incidence_span u v).mp h i i)
    obtain ⟨a, b, ho, hp⟩ := orient_positive u v q hq hn
    exact ⟨a, b, ho, robust_of_separates ⟨hp, separates_iff.mpr
      (fun i j _ => (incidence_span a b).mp ((hs ho).mp h) i j)⟩⟩
  · rintro ⟨a, b, ho, h⟩
    obtain ⟨⟨x, hx⟩, he⟩ := necessary (robust_regular h)
    apply (hs ho).mpr
    apply (incidence_span a b).mpr
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact (single_rest _ _).mpr ⟨_, hx.2, by exact_mod_cast (hx.1 i).ne'⟩
    · exact separates_iff.mp he _ _ hij

end TopComb.RainbowRado
