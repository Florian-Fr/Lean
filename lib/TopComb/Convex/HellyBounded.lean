module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Helly's theorem with a bounded finite intersection

Rademacher and Schoenberg, *Helly's theorems on convex domains and
Tchebycheff's approximation problem* (1950), Theorem 2 and the application
to vertical segments on pp. 245–246.
-/

@[expose] public section

noncomputable section

open Set Polynomial

namespace TopComb

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a family of closed convex sets it suffices that some finite subfamily
have bounded intersection. All the individual sets may be unbounded. -/
theorem helly_of_bounded_finset {F : ι → Set E} (hc : ∀ i, Convex ℝ (F i))
    (hcl : ∀ i, IsClosed (F i)) (B : Finset ι) (hb : Bornology.IsBounded (⋂ i ∈ B, F i))
    (h : ∀ J : Finset ι, J.card ≤ Module.finrank ℝ E + 1 → (⋂ i ∈ J, F i).Nonempty) :
    (⋂ i, F i).Nonempty := by
  classical
  let := FiniteDimensional.proper ℝ E
  have hK : IsCompact (⋂ i ∈ B, F i) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_iInter fun i => isClosed_iInter fun _ => hcl i, hb⟩
  refine (hK.inter_iInter_nonempty F hcl ?_).mono inter_subset_right
  intro J
  obtain ⟨x, hx⟩ := Convex.helly_theorem' (s := B ∪ J)
    (fun i _ => hc i) (fun I _ hI => h I hI)
  exact ⟨x, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hx i (Finset.mem_union_left J hi),
    mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hx i (Finset.mem_union_right B hi)⟩

/-- The exact-cardinality formulation of Helly's theorem with a bounded
finite intersection. -/
theorem helly_of_bounded_finset_exact {F : ι → Set E} (hc : ∀ i, Convex ℝ (F i))
    (hcl : ∀ i, IsClosed (F i)) (B : Finset ι) (hb : Bornology.IsBounded (⋂ i ∈ B, F i))
    (hn : (Module.finrank ℝ E : ℕ∞) + 1 ≤ ENat.card ι)
    (h : ∀ J : Finset ι, J.card = Module.finrank ℝ E + 1 → (⋂ i ∈ J, F i).Nonempty) :
    (⋂ i, F i).Nonempty := by
  apply helly_of_bounded_finset hc hcl B hb
  intro I hI
  have hJ : ∃ J : Finset ι, I ⊆ J ∧ J.card = Module.finrank ℝ E + 1 := by
    by_cases hinf : Infinite ι
    · exact Infinite.exists_superset_card_eq _ _ hI
    · let := Finite.of_not_infinite hinf
      let := Fintype.ofFinite ι
      refine Finset.exists_superset_card_eq hI ?_
      rw [ENat.card_eq_coe_fintype_card, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hn
      exact hn
  obtain ⟨J, hIJ, hcard⟩ := hJ
  obtain ⟨x, hx⟩ := h J hcard
  exact ⟨x, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hx i (hIJ hi)⟩

/-- Evaluate a polynomial given by its first n coefficients, with higher
coefficients understood to vanish. -/
def evalCoefficients (n : ℕ) (x : ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (leval x).comp ((degreeLT ℝ n).subtype.comp (degreeLTEquiv ℝ n).symm.toLinearMap)

theorem evalCoefficients_apply (n : ℕ) (x : ℝ) (a : Fin n → ℝ) :
    evalCoefficients n x a = ((degreeLTEquiv ℝ n).symm a).val.eval x := rfl

theorem evalCoefficients_of_poly {n : ℕ} {P : ℝ[X]} (hP : P ∈ degreeLT ℝ n) (x : ℝ) :
    evalCoefficients n x (degreeLTEquiv ℝ n ⟨P, hP⟩) = P.eval x := by
  rw [evalCoefficients_apply, LinearEquiv.symm_apply_apply]

/-- Polynomial transversals of vertical segments, the application of Helly's theorem in
Rademacher and Schoenberg (1950). A finite family of vertical segments admits a common
polynomial graph of degree at most m if every subfamily of size at most m + 2 admits such a
graph. -/
theorem polynomial_vertical_intervals (m : ℕ) (s : Finset ι) (x l u : ι → ℝ)
    (h : ∀ I ⊆ s, I.card ≤ m + 2 → ∃ P : ℝ[X], P.degree ≤ m ∧
      ∀ i ∈ I, P.eval (x i) ∈ Icc (l i) (u i)) :
    ∃ P : ℝ[X], P.degree ≤ m ∧ ∀ i ∈ s, P.eval (x i) ∈ Icc (l i) (u i) := by
  let F := fun i => evalCoefficients (m + 1) (x i) ⁻¹' Icc (l i) (u i)
  have hc : ∀ i ∈ s, Convex ℝ (F i) := fun i _ =>
    (convex_Icc _ _).linear_preimage _
  have hi : (⋂ i ∈ s, F i).Nonempty := by
    apply Convex.helly_theorem' hc
    intro I hI hcard
    rw [Module.finrank_pi, Fintype.card_fin] at hcard
    obtain ⟨P, hP, hPI⟩ := h I hI hcard
    have hp : P ∈ degreeLT ℝ (m + 1) := by rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]; exact hP
    refine ⟨degreeLTEquiv ℝ (m + 1) ⟨P, hp⟩, mem_iInter₂.mpr fun i hi => ?_⟩
    change evalCoefficients _ _ _ ∈ Icc _ _
    rw [evalCoefficients_of_poly hp]
    exact hPI i hi
  obtain ⟨a, ha⟩ := hi
  let p := (degreeLTEquiv ℝ (m + 1)).symm a
  refine ⟨p.val, ?_, fun i hi => mem_iInter₂.mp ha i hi⟩
  rw [← mem_degreeLE, ← degreeLT_succ_eq_degreeLE]
  exact p.property

end TopComb
