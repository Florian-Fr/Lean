module

public import Youden.DavidCoordinates
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TauCeti.MeasureTheory.Measure.PiWithDensity

/-! # Gaussian integral for one observation above the mean

Fix the last observation as the distinguished one. In mean coordinates the event is a positive
orthant. Integrating out the independent scalar variable gives the quadratic form on that
orthant used in David's asymptotic formula.
-/

@[expose] public section

noncomputable section

namespace Youden

open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal

def positiveOrthant (m : ℕ) : Set (Fin m → ℝ) := {y | ∀ i, 0 < y i}

theorem measurableSet_positiveOrthant (m : ℕ) : MeasurableSet (positiveOrthant m) := by
  rw [positiveOrthant, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- Half the squared norm of a zero-sum vector after its last coordinate is dropped. -/
def orthantQuadratic {m : ℕ} (y : Fin m → ℝ) (b : ℝ := 1) : ℝ := ((∑ i, (y i)^2) + b * (∑ i, y i)^2) / 2

@[fun_prop] theorem measurable_orthantQuadratic (m : ℕ) (b : ℝ) :
    Measurable (fun y : Fin m → ℝ => orthantQuadratic y b) := by
  unfold orthantQuadratic
  fun_prop

def orthantIntegral (m : ℕ) (b : ℝ := 1) : ℝ≥0∞ :=
  ∫⁻ y in positiveOrthant m, ENNReal.ofReal (exp (-orthantQuadratic y b))

def standardWeight {n : ℕ} (z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2*π))⁻¹ ^ n * exp (-(∑ i, (z i)^2) / 2))

@[fun_prop] theorem measurable_standardWeight (n : ℕ) : Measurable (standardWeight (n := n)) := by
  unfold standardWeight
  fun_prop

theorem gaussSamples_density (n : ℕ) :
    gaussSamples n = volume.withDensity (standardWeight (n := n)) := by
  have hi : (fun _ : Fin n => gaussianReal 0 1) =
      (fun _ : Fin n => volume.withDensity (gaussianPDF 0 1)) :=
    funext fun _ => gaussianReal_of_var_ne_zero 0 one_ne_zero
  let : SigmaFinite (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  rw [gaussSamples, hi]
  rw [TauCeti.pi_withDensity (fun _ : Fin n => (volume : Measure ℝ)) (fun _ => measurable_gaussianPDF 0 1)]
  congr 1
  funext z
  simp only [standardWeight, gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one,
    mul_one, sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => mul_nonneg (by positivity) (exp_pos _).le),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]

private def lowerObservations (m : ℕ) : Set (Fin (m+1) → ℝ) :=
  {z | ∀ i : Fin m, z i.castSucc < (∑ j, z j)/(m+1 : ℕ)}

private theorem measurable_lowerObservations (m : ℕ) : MeasurableSet (lowerObservations m) := by
  change MeasurableSet {z : Fin (m+1) → ℝ | ∀ i : Fin m, z i.castSucc < (∑ j, z j)/(m+1 : ℕ)}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply _) (by fun_prop)

private theorem lowerObservations_meanCoordinates {m : ℕ} (t : ℝ) (y : Fin m → ℝ) :
    meanCoordinates t y ∈ lowerObservations m ↔ y ∈ positiveOrthant m := by
  have hn : (((m+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  change (∀ i, meanCoordinates t y (Fin.castSucc i) < (∑ j, meanCoordinates t y j)/(m+1 : ℕ)) ↔ _
  simp only [meanCoordinates_castSucc, sum_meanCoordinates, mul_div_cancel_left₀ _ hn, sub_lt_self_iff]
  rfl

theorem meanWeight_integral (m : ℕ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (exp (-(((m+1 : ℕ) : ℝ) / 2) * t^2)) =
      ENNReal.ofReal (√(π / (((m+1 : ℕ) : ℝ) / 2))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by positivity))
    (Filter.Eventually.of_forall (fun x => (exp_pos _).le)), integral_gaussian]

private theorem integrand_meanCoordinates (m : ℕ) (t : ℝ) (y : Fin m → ℝ) :
    (lowerObservations m).indicator standardWeight (meanCoordinates t y) =
      ENNReal.ofReal ((√(2*π))⁻¹ ^ (m+1) * exp (-(((m+1 : ℕ) : ℝ)/2)*t^2)) *
        (positiveOrthant m).indicator (fun y => ENNReal.ofReal (exp (-orthantQuadratic y))) y := by
  by_cases h : y ∈ positiveOrthant m
  · rw [indicator_of_mem h, indicator_of_mem ((lowerObservations_meanCoordinates t y).2 h),
      ← ENNReal.ofReal_mul (by positivity), standardWeight, sum_sq_meanCoordinates]
    congr 1
    rw [mul_assoc, ← exp_add]
    congr 2
    unfold orthantQuadratic
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((lowerObservations_meanCoordinates t y).1 h')),
      mul_zero]

/-- The unnormalized positive-orthant integral for the event that all observations except
the last lie strictly below their mean. -/
theorem gaussSamples_lower_eq_orthant (m : ℕ) :
    gaussSamples (m+1) {z | ∀ i : Fin m, z i.castSucc < (∑ j, z j)/(m+1 : ℕ)} =
      (m+1 : ℕ) * (ENNReal.ofReal ((√(2*π))⁻¹ ^ (m+1)) *
        ENNReal.ofReal (√(π / (((m+1 : ℕ) : ℝ) / 2)))) * orthantIntegral m := by
  change gaussSamples (m+1) (lowerObservations m) = _
  rw [gaussSamples_density, withDensity_apply _ (measurable_lowerObservations m),
    ← lintegral_indicator (measurable_lowerObservations m),
    lintegral_meanCoordinates m _ ((measurable_standardWeight _).indicator (measurable_lowerObservations m))]
  have hweight : Measurable (fun y : Fin m → ℝ => ENNReal.ofReal (exp (-orthantQuadratic y))) :=
    (measurable_orthantQuadratic m 1).neg.exp.ennreal_ofReal
  simp_rw [integrand_meanCoordinates, lintegral_const_mul _ (hweight.indicator (measurableSet_positiveOrthant m)),
    lintegral_indicator (measurableSet_positiveOrthant m)]
  unfold orthantIntegral
  rw [lintegral_mul_const _ (by fun_prop)]
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (√(2*π))⁻¹ ^ (m+1))]
  rw [lintegral_const_mul _ (by fun_prop), meanWeight_integral]
  ac_rfl

end Youden
