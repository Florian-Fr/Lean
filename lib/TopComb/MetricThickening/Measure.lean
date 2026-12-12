module

public import TopComb.MetricThickening.Metric
public import TopComb.MetricThickening.WassersteinMeasure

@[expose] public section

/-!
# Metric thickenings as spaces of probability measures

The finite law underlying a point of a metric thickening determines a probability measure.
This identification is injective when singletons are measurable, and identifies the metric
with TauCeti's first Wasserstein distance, as in Section 2.3 of arXiv:2106.14677.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TopComb.MetricThickening

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {δ : ℝ}

/-- The finite probability measure represented by a point of the metric thickening. -/
def toMeasure (μ : MetricThickening X δ) : Measure X := μ.toFiniteProbability.toMeasure

instance (μ : MetricThickening X δ) : IsProbabilityMeasure μ.toMeasure :=
  inferInstanceAs (IsProbabilityMeasure μ.toFiniteProbability.toMeasure)

@[simp] theorem toMeasure_dirac (hδ : 0 ≤ δ) (x : X) :
    (dirac hδ x).toMeasure = Measure.dirac x := FiniteProbability.toMeasure_dirac x

variable [MeasurableSingletonClass X]

@[simp] theorem toMeasure_singleton (μ : MetricThickening X δ) (x : X) :
    μ.toMeasure {x} = ENNReal.ofReal (μ.weights x) :=
  μ.toFiniteProbability.toMeasure_singleton x

/-- The probability measure uniquely determines the point of a metric thickening. -/
theorem toMeasure_injective : Function.Injective (toMeasure (X := X) (δ := δ)) :=
  FiniteProbability.toMeasure_injective.comp toFiniteProbability_injective

/-- The represented measure is carried by the support of the finite law. -/
theorem ae_mem_support (μ : MetricThickening X δ) :
    ∀ᵐ x ∂μ.toMeasure, x ∈ μ.weights.support := μ.toFiniteProbability.ae_mem_support

/-- The metric on a thickening is the real first Wasserstein distance between its probability
measures (Section 2.3 of arXiv:2106.14677). -/
theorem dist_eq_wassersteinEDist (μ ν : MetricThickening X δ) :
    dist μ ν = (TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure).toReal :=
  FiniteProbability.dist_eq_wassersteinEDist μ.toFiniteProbability ν.toFiniteProbability

end TopComb.MetricThickening
