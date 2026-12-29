module

public import TopComb.ShortIE.Cost
public import TopComb.ShortIE.Measures

/-! # The upper bound of arXiv:1207.2591

Theorem 1.1 for a Venn diagram and for an arbitrary measurable family.
The computation on standardized inputs is deterministic, so its operation
bound also bounds the expected number of operations.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset Real MeasureTheory

variable {n : ℕ} {V : Diagram n}

theorem binomial_bound (hm : 2 ≤ #V) (hn : ∀ A ∈ V, A.Nonempty) :
    (terms n (bound n #V) : ℝ) ≤ (#V : ℝ) ^ (160 * (log n)^2 : ℝ) := by
  have h : terms n (bound n #V) ≤ scale n #V :=
    (terms_le n _).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (#V+1)*(n+1)))
  exact (Nat.cast_le.mpr h).trans (scale_growth hm (dimension_pos hm hn) (region_count_le V))

private theorem cost_scale (hm : 2 ≤ #V) (hn : ∀ A ∈ V, A.Nonempty) :
    (compute V).2 ≤ 16384 * (scale n #V)^7 := by
  have hw : n^score V (best V n) ≤ (n+1)^bound n #V :=
    (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
      (Nat.pow_le_pow_right (by omega) (best_bound V hm hn))
  let S := scale n #V
  have ha : (#V+1)*(n+1) ≤ S := Nat.le_mul_of_pos_right _
    (by positivity : 0 < (n+1)^bound n #V)
  have hv : #V+1 ≤ S := (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans ha
  have hx : n+1 ≤ S := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans ha
  have hw' : n^score V (best V n)+1 ≤ 2*S := by
    have hs : (n+1)^bound n #V ≤ S :=
      Nat.le_mul_of_pos_left _ (by positivity : 0 < (#V+1)*(n+1))
    omega
  refine (cost_le V).trans ?_
  calc
    _ ≤ 4096*S*S^4*(2*S)^2 := by gcongr
    _ = 16384*S^7 := by ring

/-- The algorithmic part of Theorem 1.1. The second projection counts the
operations charged by `compute` for the standardized Venn diagram. -/
theorem computation_bound (hm : 2 ≤ #V) (hn : ∀ A ∈ V, A.Nonempty) :
    ((compute V).2 : ℝ) ≤ 16384 * (#V : ℝ) ^ (1120 * (log n)^2 : ℝ) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (cost_scale hm hn)
  push_cast at h
  rw [show (1120 * (log n)^2 : ℝ) = 160 * (log n)^2 * (7 : ℕ) by norm_num; ring,
    Real.rpow_mul_natCast (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (scale_growth hm (dimension_pos hm hn) (region_count_le V)) _) (by norm_num))

/-- Theorem 1.1 of arXiv:1207.2591, including the support, the signs and
the quasi-polynomial bound for the operations that `compute` charges. -/
theorem short_formula {X : Type*} [MeasurableSpace X] (F : Fin n → Set X)
    (hF : ∀ i, MeasurableSet (F i)) (hm : 2 ≤ #(venn F)) :
    let W := venn F
    Formula F (fun T => (coeff W T : ℝ)) ∧
    (∀ T, coeff W T ≠ 0 ↔ T ∈ (compute W).1) ∧
    (∀ T ∈ (compute W).1, |coeff W T| = 1) ∧
    #(compute W).1 ≤ terms n (bound n #W) ∧
    (terms n (bound n #W) : ℝ) ≤ (#W : ℝ) ^ (160 * (log n)^2 : ℝ) ∧
    ((compute W).2 : ℝ) ≤ 16384 * (#W : ℝ) ^ (1120 * (log n)^2 : ℝ) := by
  have hn : ∀ A ∈ venn F, A.Nonempty := fun _ ha => (mem_venn.mp ha).1
  simp only [compute_eq]
  exact ⟨(formula_iff hF _).mpr (coeff_valid hn),fun _ => coeff_ne_zero,
    fun _ h => coeff_abs h,output_bound hm hn,binomial_bound hm hn,computation_bound hm hn⟩

/-- A Venn diagram with just one region requires a single term. -/
theorem single_region {X : Type*} [MeasurableSpace X] (F : Fin n → Set X)
    (hF : ∀ i, MeasurableSet (F i)) (h : #(venn F) = 1) :
    ∃ i : Fin n, Formula F (fun T => if T = {i} then 1 else 0) := by
  obtain ⟨A,ha⟩ := card_eq_one.mp h
  have he : A ∈ venn F := by simp [ha]
  obtain ⟨i,hi⟩ := (mem_venn.mp he).1
  refine ⟨i,(formula_iff hF _).mpr ?_⟩
  simp [Valid,ha,hi]

end TopComb.ShortIE
