module

public import TopComb.ClosedComplements.Cohomology

@[expose] public section

/-!
# Sets that separate a manifold

Consequences of the theorems on complements of closed sets of small covering dimension, for a closed
subset `A` of a Hausdorff `n`-manifold `M` without boundary.

* If `M` is path connected and `M ∖ A` is not, then `dim A ≥ n - 1`
  (`ClosedComplements.le_coveringDim_add_one_of_not_pathConnectedSpace`).
* If `A` has an interior point, then `dim A ≥ n` (`ClosedComplements.le_coveringDim_of_interior`).
* The complement of a closed countable set in a path connected manifold of dimension at least two is
  path connected (`ClosedComplements.pathConnectedSpace_compl_of_countable`).
-/

noncomputable section

open Set Topology Module

namespace TopComb.ClosedComplements

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} {A : Set M}

/-- **A closed set that separates an `n`-manifold has dimension at least `n - 1`**: if `M` is a path
connected `n`-manifold and `A` a closed set such that `M ∖ A` is not path connected, then
`n ≤ dim A + 1`. -/
theorem le_coveringDim_add_one_of_not_pathConnectedSpace [PathConnectedSpace M]
    (hn : finrank ℝ E = n) (hA : IsClosed A) (h : ¬ PathConnectedSpace (Aᶜ : Set M)) :
    (n : WithBot ℕ∞) ≤ coveringDim A + 1 := by
  by_contra! hlt
  exact h (pathConnectedSpace_compl_of_coveringDim_lt hn hA (by exact_mod_cast hlt))

/-- **A closed set with an interior point in an `n`-manifold has dimension at least `n`.** -/
theorem le_coveringDim_of_interior (hn : finrank ℝ E = n) (hA : IsClosed A)
    (h : (interior A).Nonempty) : (n : WithBot ℕ∞) ≤ coveringDim A := by
  by_contra! hlt
  rcases eq_empty_or_exists_hasCoveringDimLE (q := 0) (by simpa using hlt) with rfl | ⟨e, he, hq⟩
  · simp at h
  · obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy, hy'⟩ := (dense_compl hn hA he (by omega)).inter_open_nonempty _
      isOpen_interior ⟨x, hx⟩
    exact hy' (interior_subset hy)

/-- **The complement of a closed countable set** in a path connected Hausdorff manifold of dimension
at least two is path connected. -/
theorem pathConnectedSpace_compl_of_countable [PathConnectedSpace M] (hn : finrank ℝ E = n)
    (h2 : 2 ≤ n) (hA : IsClosed A) (hc : A.Countable) : PathConnectedSpace (Aᶜ : Set M) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace A := hA.locallyCompactSpace
  have : Countable A := hc
  have : NormalSpace A := inferInstance
  have hdim : HasCoveringDimLE A 0 := hasCoveringDimLE_of_countable_isClosed_cover
    (F := fun a : A => ({a} : Set A)) (fun _ => isClosed_singleton) (iUnion_of_singleton A)
    fun _ => hasCoveringDimLE_zero_of_subsingleton _
  exact pathConnectedSpace_compl hn hA hdim h2

end TopComb.ClosedComplements
