module

public import TopComb.MetricCurves.HausdorffMeasure
import Mathlib.Topology.Connected.HausdorffMeasure
import TauCeti.Analysis.ConstantSpeed

/-!
# Chapter 2, Section 6: length and Hausdorff measure

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.6, pp. 53–55.

The one-dimensional Hausdorff measure `μH[1]` has the normalization of the book: the measure of a
segment of length `1` is `1`.
-/

@[expose] public section

open Set MeasureTheory Measure TopComb.MetricCurves
open scoped ENNReal

namespace MetricGeometry

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Lemma 2.6.1** (p. 53): the one-dimensional Hausdorff measure of a connected metric space is at
least its diameter. -/
theorem lemma_2_6_1 [PreconnectedSpace X] : Metric.ediam (univ : Set X) ≤ μH[1] (univ : Set X) :=
  isPreconnected_univ.ediam_le_hausdorffMeasure

/-- **Lemma 2.6.1** (p. 53) for connected subsets of a metric space. -/
theorem lemma_2_6_1_subset {S : Set X} (hS : IsPreconnected S) : Metric.ediam S ≤ μH[1] S :=
  hS.ediam_le_hausdorffMeasure

variable {γ : ℝ → X} {a b : ℝ}

/-- **Theorem 2.6.2** (p. 54): the length of a simple curve is the one-dimensional Hausdorff measure
of its image. The length may be infinite. -/
theorem theorem_2_6_2 (hγ : ContinuousOn γ (Icc a b)) (h : IsSimpleOn γ (Icc a b)) :
    eVariationOn γ (Icc a b) = μH[1] (γ '' Icc a b) :=
  h.eVariationOn_eq_hausdorffMeasure hγ

/-- **Remark 2.6.3** (p. 54): the length of any curve is at least the measure of its image. The
proof does not use the continuity of `γ`. -/
theorem remark_2_6_3 (γ : ℝ → X) (a b : ℝ) : μH[1] (γ '' Icc a b) ≤ eVariationOn γ (Icc a b) :=
  eVariationOn.hausdorffMeasure_image_le γ (Icc a b)

/-- **Exercise 2.6.4** (p. 55): the length of a curve `γ : [a, b] → X` is the sum over `k ∈ ℕ ∪ {∞}`
of `k μ₁({x : γ⁻¹(x) has k elements})`, where `∞ · 0 = 0`. -/
theorem exercise_2_6_4 (hγ : ContinuousOn γ (Icc a b)) : eVariationOn γ (Icc a b) =
    ∑' k : ℕ∞, (k : ℝ≥0∞) * μH[1] {x | (Icc a b ∩ γ ⁻¹' {x}).encard = k} :=
  eVariationOn_eq_tsum_mul_hausdorffMeasure hγ

end MetricGeometry
