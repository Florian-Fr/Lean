module

public import TopComb.LengthStructures.Speed

/-!
# Chapter 2, Section 7: length and speed

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.7, p. 55: the length of a
curve with continuous speed.

The speed of a curve `γ : [a, b] → X` at `t` is the limit of `d(γ(s), γ(t)) / |s - t|` for `s → t`
in `[a, b]`, `s ≠ t`.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Exercise 2.7.3** (p. 55): if the speed `v t` of the curve `γ` exists for all `t ∈ [a, b]` and
is continuous on `[a, b]`, then the length of `γ` is the integral of the speed. -/
theorem exercise_2_7_3 {X : Type*} [MetricSpace X] {γ : ℝ → X} {a b : ℝ} {v : ℝ → ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b))
    (h : ∀ t ∈ Icc a b,
      Tendsto (fun s => dist (γ s) (γ t) / |s - t|) (𝓝[Icc a b \ {t}] t) (𝓝 (v t))) :
    eVariationOn γ (Icc a b) = ENNReal.ofReal (∫ t in a..b, v t) :=
  TopComb.LengthStructures.eVariationOn_eq_integral_of_tendsto_speed hab hv h

end MetricGeometry
