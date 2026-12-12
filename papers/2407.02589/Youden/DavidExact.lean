module

public import Youden.OneAbove
public import Youden.Samples
public import Youden.DavidRadial
public import Youden.DavidSimplexLimit

/-! # David's one-positive probability

The centered-sample event factors exactly as a Gamma prefactor times a bounded
expectation on the simplex. Its limit gives the one-positive asymptotic used for
nonconvex Gaussian position.
-/

@[expose] public section

noncomputable section

namespace Youden

open Set MeasureTheory Filter Asymptotics Real

/-- Exact probability of one observation above the mean in a sample of size `d+2`. -/
theorem youden_eq_prefactor_mul_simplex (d : ℕ) :
    (youden (d+2) 1).toReal = davidPrefactor d * simplexExpectation d := by
  rw [one_above_integral_event d (ae_samples_no_ties (by omega)), Measure.real,
    gaussSamples_lower_eq_orthant (d+1)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (√(2*π))⁻¹ ^ (d+1+1)), ENNReal.toReal_ofReal (sqrt_nonneg _)]
  have h := orthantIntegral_eq_simplex d (k := 1) one_pos
  simp only [inv_one, mul_one, simplexKernelExpectation_one] at h
  rw [h, davidPrefactor_eq_product]
  push_cast
  ring_nf

/-- The direct Gaussian asymptotic for David's one-positive probability. -/
theorem david_one_asymptotic : (fun n => (youden n 1).toReal) ~[atTop] davidTerm :=
  david_isEquivalent_of_factorization
    (Eventually.of_forall youden_eq_prefactor_mul_simplex) tendsto_simplexExpectation

end Youden
