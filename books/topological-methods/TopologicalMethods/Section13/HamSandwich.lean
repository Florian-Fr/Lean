module

public import TopComb.Convex.HalfspaceDepth
public import TopComb.MassPartition.HamSandwich

/-!
# Section 13: the ham sandwich theorem

A. Björner, *Topological methods*, Corollary 13.7 and the text after it, p. 1865.

An affine hyperplane in `ℝᵈ` is a set `{y | ⟨u, y⟩ = a}` with `u ≠ 0`. It bisects a set if both
open sides contain half of the measure. The volume of a set is its outer Lebesgue measure, which is
the Lebesgue measure for measurable sets.
-/

public section

open MeasureTheory Set TopComb
open scoped ENNReal

namespace TopologicalMethods

/-- **Corollary 13.7** (the ham sandwich theorem, p. 1865): for `d ≥ 1` bounded sets in `ℝᵈ` there
is an affine hyperplane that bisects all of them. The sets need not be measurable. -/
theorem corollary_13_7 {d : ℕ} (hd : d ≠ 0) (E : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hb : ∀ i, Bornology.IsBounded (E i)):
    ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ a : ℝ, ∀ i,
      volume (E i ∩ {y | a < inner ℝ u y}) = volume (E i) / 2 ∧
        volume (E i ∩ {y | inner ℝ u y < a}) = volume (E i) / 2 := by
  have (i : Fin d) : IsFiniteMeasure (volume.restrict (E i)) :=
    isFiniteMeasure_restrict.2 (hb i).measure_lt_top.ne
  obtain ⟨u, hu, a, h⟩ := MassPartition.exists_hyperplane_bisecting_of_absolutelyContinuous hd
    (fun i => volume.restrict (E i)) fun i => Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self
  refine ⟨u, hu, a, fun i => ?_⟩
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) => inner ℝ u y := by fun_prop
  have h1 := h i
  rwa [Measure.restrict_apply (measurableSet_lt measurable_const hc.measurable),
    Measure.restrict_apply (measurableSet_lt hc.measurable measurable_const),
    Measure.restrict_apply_univ, inter_comm, inter_comm _ (E i)] at h1

/-- **Section 13, the theorem of Živaljević and Vrećica for `k = 1`** (p. 1865): for every Borel
probability measure `μ` on `ℝᵈ` there is a point `x` such that every closed halfspace `H` that
contains `x` satisfies `μ(H) ≥ 1/(d + 1)`. -/
theorem section_13_center_transversal_one {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : ∃ x : EuclideanSpace ℝ (Fin d), ∀ (u : EuclideanSpace ℝ (Fin d))
      (a : ℝ), u ≠ 0 → a ≤ inner ℝ u x → 1 / (d + 1 : ℝ≥0∞) ≤ μ {y | a ≤ inner ℝ u y} := by
  obtain ⟨x, hx⟩ := depthRegion_nonempty μ
  refine ⟨x, fun u a _ ha => ?_⟩
  have h := hx (innerSL ℝ u) a ha
  rw [finrank_euclideanSpace_fin, probReal_univ, mul_one] at h
  rw [← ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)]
  simpa [ENNReal.toReal_add, measureReal_def] using h

/-- **Section 13, Rado's theorem** (p. 1865): let `E` be a set in `ℝᵈ` of finite measure.
There is a point `x` such that every closed halfspace that contains `x` contains at least the
fraction `1/(d + 1)` of `E`. -/
theorem section_13_rado {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume E ≠ ∞) :
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ (u : EuclideanSpace ℝ (Fin d)) (a : ℝ), u ≠ 0 →
      a ≤ inner ℝ u x → volume E / (d + 1) ≤ volume (E ∩ {y | a ≤ inner ℝ u y}) := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hE
  obtain ⟨x, hx⟩ := depthRegion_nonempty (volume.restrict E)
  refine ⟨x, fun u a _ ha => ?_⟩
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) => inner ℝ u y := by fun_prop
  have h := hx (innerSL ℝ u) a ha
  rw [finrank_euclideanSpace_fin, measureReal_def, measureReal_def, Measure.restrict_apply_univ,
    Measure.restrict_apply (measurableSet_le measurable_const (by fun_prop)), inter_comm] at h
  rw [← ENNReal.toReal_le_toReal (ENNReal.div_ne_top hE (by simp))
    (measure_ne_top_of_subset inter_subset_left hE)]
  simpa [ENNReal.toReal_add, div_eq_inv_mul] using h

end TopologicalMethods
