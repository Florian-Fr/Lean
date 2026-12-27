module

public import TopComb.Convex.WeakSeparation

/-!
# Chapter 1: Separation of disjoint convex sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.2, p. 6.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

/-- **Theorem 1.2.4** (p. 6), the separation theorem, first part. Two disjoint nonempty convex sets
`C` and `D` in `ℝ^d` lie in opposite closed halfspaces of a hyperplane: there are a unit vector `a`
and a number `b` such that `⟨a, x⟩ ≥ b` for all `x ∈ C` and `⟨a, x⟩ ≤ b` for all `x ∈ D`. The sets
need not be closed. -/
theorem theorem_1_2_4_weak {d : ℕ} {C D : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C)
    (hD : Convex ℝ D) (hCD : C ∩ D = ∅) (hCn : C.Nonempty) (hDn : D.Nonempty) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖a‖ = 1 ∧ (∀ x ∈ C, b ≤ ⟪a, x⟫) ∧
      ∀ x ∈ D, ⟪a, x⟫ ≤ b := by
  obtain ⟨c, hc⟩ := hCn
  obtain ⟨e, he⟩ := hDn
  have hdisj : Disjoint C D := disjoint_iff_inter_eq_empty.2 hCD
  have hne : c ≠ e := fun h => Set.disjoint_left.1 hdisj hc (h ▸ he)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨c, e, hne⟩
  exact TopComb.exists_norm_eq_one_forall_le_inner hC hD hdisj
    (fun h => Set.disjoint_left.1 hdisj (h ▸ mem_univ e) he)
    (fun h => Set.disjoint_left.1 hdisj hc (h ▸ mem_univ c))

/-- **Theorem 1.2.4** (p. 6), first part, if one of the sets may be empty: for `d ≥ 1` the statement
holds for all disjoint convex sets different from `ℝ^d`. There is no such hyperplane for `C = ∅` and
`D = ℝ^d`. -/
theorem theorem_1_2_4_weak' {d : ℕ} (hd : 1 ≤ d) {C D : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : C ∩ D = ∅) (hC' : C ≠ univ) (hD' : D ≠ univ) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖a‖ = 1 ∧ (∀ x ∈ C, b ≤ ⟪a, x⟫) ∧
      ∀ x ∈ D, ⟪a, x⟫ ≤ b := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact TopComb.exists_norm_eq_one_forall_le_inner hC hD (disjoint_iff_inter_eq_empty.2 hCD) hC' hD'

end LecturesOnDiscreteGeometry
