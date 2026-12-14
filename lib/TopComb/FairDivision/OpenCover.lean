module

public import TopComb.FairDivision.Weighted
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Open preference sets and robust matchings

For an open set, distance to its complement is positive exactly on the set.
The whole space is handled separately because the distance to the empty set
is zero. These weights give the open-cover counterpart of the closed theorem
without a limiting argument.
-/

-- This package follows the paper's set-valued standard simplex convention.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

noncomputable section

open Set Metric
open scoped Classical

namespace TopComb.FairDivision

/-- A continuous nonnegative weight whose positivity set is the given open
set. For the whole space the weight is the constant one. -/
def openPreferenceWeight {E : Type*} [PseudoMetricSpace E] (U : Set E) (x : E) : ℝ :=
  if U = univ then 1 else infDist x Uᶜ

theorem continuous_openPreferenceWeight {E : Type*} [PseudoMetricSpace E] (U : Set E) :
    Continuous (openPreferenceWeight U) := by
  unfold openPreferenceWeight
  split_ifs
  · exact continuous_const
  · exact continuous_infDist_pt _

theorem openPreferenceWeight_nonneg {E : Type*} [PseudoMetricSpace E]
    (U : Set E) (x : E) : 0 ≤ openPreferenceWeight U x := by
  unfold openPreferenceWeight
  split_ifs
  · exact zero_le_one
  · exact infDist_nonneg

theorem openPreferenceWeight_pos_iff {E : Type*} [PseudoMetricSpace E]
    {U : Set E} (hU : IsOpen U) {x : E} : 0 < openPreferenceWeight U x ↔ x ∈ U := by
  unfold openPreferenceWeight
  split_ifs with h
  · simp [h]
  · have hne : Uᶜ.Nonempty := Set.nonempty_compl.mpr h
    rw [← hU.isClosed_compl.notMem_iff_infDist_pos hne]
    simp

/-- The open-set analogue of the closed preference matching theorem. -/
theorem open_cover_matching (m : ℕ) (π : Equiv.Perm (Fin (m + 1)))
    (U : Fin m → Fin (m + 1) → Set (Fin (m + 1) → ℝ))
    (hopen : ∀ i j, IsOpen (U i j))
    (hadm : ∀ i x, x ∈ stdSimplex ℝ (Fin (m + 1)) →
      ∃ j, x ∈ U i j ∧ 0 < x (π.symm j)) :
    ∃ x ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j₀ : Fin (m + 1),
      ∃ σ : Fin m ≃ {j // j ≠ j₀}, ∀ i, x ∈ U i (σ i) := by
  obtain ⟨x, hx, hmatch⟩ := weighted_matching m π
    (fun i j => openPreferenceWeight (U i j))
    (fun i j => (continuous_openPreferenceWeight (U i j)).continuousOn)
    (fun i j x _ => openPreferenceWeight_nonneg (U i j) x)
    (fun i x hx => by
      obtain ⟨j, hj, hp⟩ := hadm i x hx
      exact ⟨j, (openPreferenceWeight_pos_iff (hopen i j)).mpr hj, hp⟩)
  refine ⟨x, hx, fun j₀ => ?_⟩
  obtain ⟨σ, hσ⟩ := hmatch j₀
  exact ⟨σ, fun i => (openPreferenceWeight_pos_iff (hopen i (σ i))).mp (hσ i)⟩

end TopComb.FairDivision
