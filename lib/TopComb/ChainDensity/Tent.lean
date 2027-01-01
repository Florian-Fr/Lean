module

public import TopComb.ChainDensity.Neighborhood
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuous probability densities supported on a prescribed ball

Normalize a tent by its integral in the ambient measure. Its integral
against any measure finite on the chosen ball is finite.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt TopComb.RealChains TopComb.RealChainMetric Filter
open MeasureTheory MeasureTheory.Measure Metric
open scoped MeasureTheory Topology ENNReal NNReal Classical

namespace TopComb.ChainDensity

variable {n : ℕ} {a r s : ℕ → ℕ}
variable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E]

/-- Nonnegative real-valued function viewed as a weight. -/
def weightOf (g : E → ℝ) (y : E) := ENNReal.ofReal (g y)

/-- A bounded continuous probability density for the ambient measure. -/
structure Density (ν : Measure E) (g : E → ℝ) : Prop where
  continuous : Continuous g
  bounded : ∃ B : ℝ, ∀ y, 0 ≤ g y ∧ g y ≤ B
  integral : (∫⁻ y, weightOf g y ∂ν) = 1

theorem Density.weight_continuous {ν : Measure E} {g : E → ℝ} (h : Density ν g) :
    Continuous (weightOf g) := ENNReal.continuous_ofReal.comp h.continuous

theorem Density.probability {ν : Measure E} {g : E → ℝ} (h : Density ν g) :
    IsProbabilityMeasure (ν.withDensity (weightOf g)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,restrict_univ]
  exact h.integral

/-- Unnormalized density on a ball. -/
def tent (x : E) (R : ℝ) (y : E) := ENNReal.ofReal (R - dist y x)

omit [MeasurableSpace E] in
theorem tent_bound (x : E) (R : ℝ) (y : E) : tent x R y ≤ ENNReal.ofReal R :=
  ENNReal.ofReal_le_ofReal (sub_le_self _ dist_nonneg)

omit [MeasurableSpace E] in
theorem tent_continuous (x : E) (R : ℝ) : Continuous (tent x R) :=
  ENNReal.continuous_ofReal.comp (show Continuous (fun y => R - dist y x) by fun_prop)

variable [BorelSpace E]

theorem tent_finite {x : E} {R : ℝ} {μ : Measure E} (h : μ (ball x R) < ⊤) :
    (∫⁻ y, tent x R y ∂μ) < ⊤ := by
  have hu : tent x R ≤ (ball x R).indicator (fun _ => ENNReal.ofReal R) := by
    intro y
    by_cases hy : y ∈ ball x R
    · rw [indicator_of_mem hy]
      exact tent_bound x R y
    rw [indicator_of_notMem hy]
    exact le_of_eq (ENNReal.ofReal_eq_zero.mpr
      (sub_nonpos.mpr (le_of_not_gt (mt mem_ball.mpr hy))))
  refine (lintegral_mono hu).trans_lt ?_
  rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

theorem tent_positive {x : E} {R : ℝ} {ν : Measure E} (h : 0 < ν (ball x R)) :
    (∫⁻ y, tent x R y ∂ν) ≠ 0 := by
  intro hz
  rw [lintegral_eq_zero_iff (tent_continuous x R).measurable] at hz
  apply h.ne'
  refine measure_mono_null ?_ (ae_iff.mp hz)
  intro y hy
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (mem_ball.mp hy))).ne'

end TopComb.ChainDensity
