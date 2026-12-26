module

public import TopComb.PlanarColoredTverberg.Overview

/-!
# Section 5: the conjecture of Bárány and Larman in the plane

A. Björner, *Topological methods*, Section 5, p. 1829.
-/

public section

open TopComb Finset

namespace TopologicalMethods

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- **Section 5, the conjecture of Bárány and Larman for `d = 2`** (p. 1829; I. Bárány and
D. G. Larman): in Theorem 5.3 for the plane it is sufficient that `|Aᵢ| ≥ n`. If `A₁, A₂, A₃` are
pairwise disjoint sets of at least `n` points of the plane, then there are `n` pairwise disjoint
`3`-subsets `B₁, …, Bₙ` of the union such that `|Aᵢ ∩ Bⱼ| = 1` for all `i, j` and the sets
`conv(Bⱼ)` have a common point. -/
theorem section_5_barany_larman_plane {n : ℕ} (A : Fin 3 → Finset (E 2))
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hcard : ∀ i, n ≤ (A i).card) :
    ∃ B : Fin n → Finset (E 2), (∀ j, B j ⊆ univ.biUnion A) ∧ (∀ j, (B j).card = 3) ∧
      (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧ (∀ i j, (A i ∩ B j).card = 1) ∧
      (⋂ j, convexHull ℝ (B j : Set (E 2))).Nonempty := by
  classical
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_rainbow_simplices_plane_finset A hA hcard
  refine ⟨B, h1, fun j => ?_, h2, fun i j => by rw [inter_comm, h3], h4⟩
  rw [← inter_eq_left.2 (h1 j), inter_biUnion, card_biUnion fun i _ i' _ hii =>
    (hA i i' hii).mono inter_subset_right inter_subset_right]
  simp [h3]

end TopologicalMethods
