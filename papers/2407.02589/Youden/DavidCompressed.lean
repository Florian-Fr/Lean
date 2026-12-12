module

public import Youden.DavidOrthant

/-! # The orthant probability after Gaussian compression

Represent the sum of the `k` unmarked observations by a single normal variable of variance `k`.
If the `m` marked observations all lie below the sample mean, their signed distances from that
mean belong to the positive orthant. The compression retains the quadratic factor `1/k` on
the squared sum of the distances. -/

@[expose] public section

noncomputable section
namespace Youden
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

private def below (m k : ℕ) : Set (ℝ × (Fin m → ℝ)) :=
  {p | ∀ i, p.2 i < (p.1 + ∑ j, p.2 j) / (m+k : ℕ)}

private theorem measurable_below (m k : ℕ) : MeasurableSet (below m k) := by
  unfold below
  rw [ofPred_forall]
  exact .iInter fun i => measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) (by fun_prop)

private theorem below_iff {m k : ℕ} (hk : 0 < k) (t : ℝ) (y : Fin m → ℝ) :
    ((k : ℝ)*t + ∑ i, y i, fun i => t-y i) ∈ below m k ↔ y ∈ positiveOrthant m := by
  have hn : ((m+k : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : (k : ℝ)*t + ∑ i, y i + (∑ i, (t-y i)) = ((m+k : ℕ) : ℝ)*t := by
    simp [Finset.sum_sub_distrib]
    ring
  change (∀ i, t - y i < ((k : ℝ)*t + ∑ i, y i + ∑ i, (t-y i))/((m+k : ℕ) : ℝ)) ↔ _
  simp only [hsum, mul_div_cancel_left₀ _ hn, sub_lt_self_iff]
  rfl

private theorem compressed_exponent {m k : ℕ} (hk : 0 < k) (t : ℝ) (y : Fin m → ℝ) :
    -((k : ℝ)*t + ∑ i, y i)^2 / (2*k) - (∑ i, (t-y i)^2)/2 =
      -(((m+k : ℕ) : ℝ)/2)*t^2 - orthantQuadratic y (k : ℝ)⁻¹ := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_add, orthantQuadratic]
  have hkr : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private def normalFactor (m k : ℕ) : ℝ := (√(2*π))⁻¹^m * (√(2*π*k))⁻¹

private theorem normalFactor_nonneg (m k : ℕ) : 0 ≤ normalFactor m k := by
  unfold normalFactor
  positivity

private def density (m k : ℕ) (p : ℝ × (Fin m → ℝ)) := gaussianPDF 0 k p.1 * standardWeight p.2

private theorem measurable_density (m k : ℕ) : Measurable (density m k) :=
  ((measurable_gaussianPDF 0 k).comp measurable_fst).mul ((measurable_standardWeight m).comp measurable_snd)

private theorem compressed_density (m k : ℕ) (hk : 0 < k) :
    (gaussianReal 0 (k : ℝ≥0)).prod (gaussSamples m) = volume.withDensity (density m k) := by
  rw [gaussianReal_of_var_ne_zero 0 (by exact_mod_cast hk.ne'), gaussSamples_density,
    prod_withDensity (measurable_gaussianPDF 0 _) (measurable_standardWeight m),
    Measure.volume_eq_prod]
  rfl

private theorem transformed_density {m k : ℕ} (hk : 0 < k) (t : ℝ) (y : Fin m → ℝ) :
    (below m k).indicator (density m k) ((k : ℝ)*t + ∑ i, y i, fun i => t-y i) =
      ENNReal.ofReal (normalFactor m k * exp (-(((m+k : ℕ) : ℝ)/2)*t^2)) *
        (positiveOrthant m).indicator (fun y => ENNReal.ofReal (exp (-orthantQuadratic y (k : ℝ)⁻¹))) y := by
  by_cases h : y ∈ positiveOrthant m
  · rw [indicator_of_mem h, indicator_of_mem ((below_iff hk t y).2 h)]
    simp only [density, gaussianPDF_def, gaussianPDFReal_def, sub_zero, standardWeight,
      NNReal.coe_natCast]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
      (mul_nonneg (normalFactor_nonneg _ _) (exp_pos _).le)]
    apply congrArg ENNReal.ofReal
    calc
      _ = normalFactor m k *
          exp (-((k : ℝ)*t+∑ i, y i)^2/(2*k) - (∑ i, (t-y i)^2)/2) := by
        rw [sub_eq_add_neg (-((k : ℝ)*t+∑ i, y i)^2/(2*k)) ((∑ i, (t-y i)^2)/2),
          Real.exp_add, ← neg_div]
        unfold normalFactor
        ring
      _ = _ := by rw [compressed_exponent hk, sub_eq_add_neg, Real.exp_add]; ac_rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (fun bad => h ((below_iff hk t y).1 bad)), mul_zero]

private theorem scalar_integral (m k : ℕ) (hk : 0 < k) :
    ∫⁻ t : ℝ, ENNReal.ofReal (exp (-(((m+k : ℕ) : ℝ)/2)*t^2)) =
      ENNReal.ofReal (√(π / (((m+k : ℕ) : ℝ)/2))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by positivity))
    (Filter.Eventually.of_forall fun t => (exp_pos _).le), integral_gaussian]

/-- The exact orthant integral for `m` fixed observations lying below the mean of `m+k`
independent Gaussians, after their remaining `k` observations are compressed to their sum. -/
theorem compressed_lower_eq_orthant (m k : ℕ) (hk : 0 < k) :
    ((gaussianReal 0 (k : ℝ≥0)).prod (gaussSamples m))
        {p | ∀ i, p.2 i < (p.1 + ∑ j, p.2 j)/(m+k : ℕ)} =
      ENNReal.ofReal (((m+k : ℕ) : ℝ) * (√(2*π))⁻¹^m * (√(2*π*k))⁻¹ *
        √(π / (((m+k : ℕ) : ℝ)/2))) * orthantIntegral m (k : ℝ)⁻¹ := by
  change ((gaussianReal 0 (k : ℝ≥0)).prod (gaussSamples m)) (below m k) = _
  rw [compressed_density m k hk, withDensity_apply _ (measurable_below m k),
    ← lintegral_indicator (measurable_below m k), lintegral_meanAndDistances m k (by omega) _
      ((measurable_density _ _).indicator (measurable_below m k))]
  have hy : Measurable fun y : Fin m → ℝ => ENNReal.ofReal (exp (-orthantQuadratic y (k : ℝ)⁻¹)) :=
    (measurable_orthantQuadratic m _).neg.exp.ennreal_ofReal
  simp_rw [transformed_density hk, lintegral_const_mul _ (hy.indicator (measurableSet_positiveOrthant m)),
    lintegral_indicator (measurableSet_positiveOrthant m)]
  unfold orthantIntegral
  rw [lintegral_mul_const _ (by fun_prop)]
  simp_rw [ENNReal.ofReal_mul (normalFactor_nonneg m k)]
  rw [lintegral_const_mul _ (by fun_prop), scalar_integral m k hk]
  unfold normalFactor
  repeat rw [ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_natCast]
  ac_rfl

end Youden
