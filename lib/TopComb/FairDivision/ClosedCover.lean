module

public import TopComb.FairDivision.Weighted
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Closed preference sets and robust matchings

Continuous distance weights approximate each closed preference set. The
weighted matching theorem gives points at all positive approximation scales.
Compactness supplies a limiting point; for each deleted room, finiteness of
the possible matchings supplies a matching occurring frequently. Passing its
distance estimates to the limit places all its choices in the closed sets.
-/

-- This package follows the paper's set-valued standard simplex convention.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

noncomputable section

open Set Metric Filter
open scoped Topology BigOperators Classical

namespace TopComb.FairDivision

/-- A continuous positive bump near a set. The explicit nonempty test is
essential because `infDist x ∅ = 0` in Mathlib. -/
def preferenceWeight {E : Type*} [PseudoMetricSpace E] (C : Set E) (δ : ℝ) (x : E) : ℝ :=
  if C.Nonempty then max 0 (δ - infDist x C) else 0

theorem continuous_preferenceWeight {E : Type*} [PseudoMetricSpace E] (C : Set E) (δ : ℝ) :
    Continuous (preferenceWeight C δ) := by
  unfold preferenceWeight
  split_ifs
  · exact continuous_const.max (continuous_const.sub (continuous_infDist_pt C))
  · exact continuous_const

theorem preferenceWeight_nonneg {E : Type*} [PseudoMetricSpace E]
    (C : Set E) (δ : ℝ) (x : E) : 0 ≤ preferenceWeight C δ x := by
  unfold preferenceWeight
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem preferenceWeight_pos_of_mem {E : Type*} [PseudoMetricSpace E]
    {C : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E} (hx : x ∈ C) :
    0 < preferenceWeight C δ x := by
  rw [preferenceWeight, ite_eq_left (show C.Nonempty from ⟨x, hx⟩),
    infDist_zero_of_mem hx, sub_zero]
  exact hδ.trans_le (le_max_right _ _)

theorem preferenceWeight_pos_iff {E : Type*} [PseudoMetricSpace E]
    {C : Set E} {δ : ℝ} {x : E} :
    0 < preferenceWeight C δ x ↔ C.Nonempty ∧ infDist x C < δ := by
  unfold preferenceWeight
  split_ifs with hC
  · simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos, hC, true_and]
  · simp [hC]

/-- A closed family with a positive-coordinate admissible choice for every
player has a matching after any specified room is deleted. The permutation
allows the cyclic relabeling used for rental and dual KKM preferences. -/
theorem closed_cover_matching (m : ℕ) (π : Equiv.Perm (Fin (m + 1)))
    (C : Fin m → Fin (m + 1) → Set (Fin (m + 1) → ℝ))
    (hclosed : ∀ i j, IsClosed (C i j))
    (hadm : ∀ i x, x ∈ stdSimplex ℝ (Fin (m + 1)) →
      ∃ j, x ∈ C i j ∧ 0 < x (π.symm j)) :
    ∃ x ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j₀ : Fin (m + 1),
      ∃ σ : Fin m ≃ {j // j ≠ j₀}, ∀ i, x ∈ C i (σ i) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδpos (n : ℕ) : 0 < δ n := by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ x ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j₀ : Fin (m + 1),
      ∃ σ : Fin m ≃ {j // j ≠ j₀}, ∀ i, 0 < preferenceWeight (C i (σ i)) (δ n) x := by
    apply weighted_matching m π (fun i j => preferenceWeight (C i j) (δ n))
    · exact fun i j => (continuous_preferenceWeight (C i j) (δ n)).continuousOn
    · exact fun i j x _ => preferenceWeight_nonneg (C i j) (δ n) x
    · intro i x hx
      obtain ⟨j, hC, hj⟩ := hadm i x hx
      exact ⟨j, preferenceWeight_pos_of_mem (hδpos n) hC, hj⟩
  choose x hx hmatch using hex
  obtain ⟨p, hp, φ, hφ, hlim⟩ := (isCompact_stdSimplex ℝ (Fin (m + 1))).tendsto_subseq hx
  refine ⟨p, hp, fun j₀ => ?_⟩
  have hfre : ∃ᶠ n in atTop, ∃ σ : Fin m ≃ {j // j ≠ j₀},
      ∀ i, 0 < preferenceWeight (C i (σ i)) (δ (φ n)) (x (φ n)) :=
    Frequently.of_forall (fun n => hmatch (φ n) j₀)
  obtain ⟨σ, hσ⟩ := Filter.frequently_exists.mp hfre
  refine ⟨σ, fun i => ?_⟩
  have hCne : (C i (σ i)).Nonempty := by
    obtain ⟨n, hn⟩ := hσ.exists
    exact (preferenceWeight_pos_iff.mp (hn i)).1
  have hbound : ∃ᶠ n in atTop, infDist (x (φ n)) (C i (σ i)) ≤ δ (φ n) :=
    hσ.mono (fun n hn => (preferenceWeight_pos_iff.mp (hn i)).2.le)
  have hdistlim : Tendsto (fun n => infDist (x (φ n)) (C i (σ i))) atTop
      (𝓝 (infDist p (C i (σ i)))) :=
    (continuous_infDist_pt (C i (σ i))).continuousAt.tendsto.comp hlim
  have hdistle : infDist p (C i (σ i)) ≤ 0 :=
    le_of_tendsto_of_tendsto_of_frequently hdistlim (hδlim.comp hφ.tendsto_atTop) hbound
  exact (hclosed i (σ i)).mem_iff_infDist_zero hCne |>.mpr
    (le_antisymm hdistle infDist_nonneg)

end TopComb.FairDivision
