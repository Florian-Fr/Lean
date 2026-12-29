module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# The isoperimetric profile of the Gaussian measure

Let `Φ` be the distribution function of the standard Gaussian measure on the line and let `φ` be its
density. The function `I = φ ∘ Φ⁻¹` on the open unit interval is the Gaussian measure of the
boundary of a half-space as a function of the measure of the half-space. It satisfies
`I' = -Φ⁻¹` and `I'' = -1 / I`.

* `TopComb.gaussianProfile`: the function `I`.
* `TopComb.hasDerivAt_quantile_gaussianReal`: the derivative `1 / I` of `Φ⁻¹`.
* `TopComb.hasDerivAt_gaussianProfile`, `TopComb.deriv_deriv_gaussianProfile`: the derivatives.
* `TopComb.one_sub_cdf_gaussianReal_le`: `1 - Φ t ≤ exp (-t² / 2) / 2` for `t ≥ 0`.

## References

* S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, Ann. Probab. 25 (1997), 206–214.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set

namespace TopComb

/-- The isoperimetric profile `φ ∘ Φ⁻¹` of the Gaussian measure, where `Φ` is the distribution
function and `φ` the density of the standard Gaussian measure on the line. It is meaningful on the
open unit interval. -/
noncomputable def gaussianProfile (u : ℝ) : ℝ :=
  gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u)

/-- The quantile function is a left inverse of the distribution function. -/
theorem quantile_cdf_gaussianReal (x : ℝ) :
    (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) x) = x :=
  Measure.quantile_cdf _ ((strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    ⟨cdf_gaussianReal_pos 0 one_ne_zero x, cdf_gaussianReal_lt_one 0 one_ne_zero x⟩

/-- The quantile function is a right inverse of the distribution function. -/
theorem cdf_quantile_gaussianReal {u : ℝ} (hu : u ∈ Ioo 0 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u) = u :=
  Measure.cdf_quantile _ (contDiff_cdf_gaussianReal (n := 0) 0 one_ne_zero).continuous hu.1 hu.2

@[simp]
theorem gaussianProfile_cdf (x : ℝ) :
    gaussianProfile (cdf (gaussianReal 0 1) x) = gaussianPDFReal 0 1 x := by
  rw [gaussianProfile, quantile_cdf_gaussianReal]

theorem gaussianProfile_pos (u : ℝ) : 0 < gaussianProfile u :=
  gaussianPDFReal_pos 0 1 _ one_ne_zero

theorem gaussianProfile_ne_zero (u : ℝ) : gaussianProfile u ≠ 0 :=
  (gaussianProfile_pos u).ne'

/-- The standard Gaussian density is at most `1`. -/
theorem gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal]
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    rw [Real.one_le_sqrt]
    push_cast
    linarith [Real.two_le_pi]
  have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  exact (mul_le_mul (inv_le_one_of_one_le₀ h1) h2 (Real.exp_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

theorem gaussianProfile_le_one (u : ℝ) : gaussianProfile u ≤ 1 :=
  gaussianPDFReal_zero_one_le_one _

/-- The derivative of the standard Gaussian density. -/
theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h : HasDerivAt (fun y : ℝ => (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
      Real.exp (-(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))))
      ((√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
        (Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) * (-(2 * (x - 0)) /
          (2 * ((1 : NNReal) : ℝ))))) x := by
    refine ((HasDerivAt.div_const ?_ _).exp).const_mul _
    exact ((((hasDerivAt_id x).sub_const 0).pow 2).neg).congr_deriv (by simp)
  rw [gaussianPDFReal_def]
  refine h.congr_deriv ?_
  push_cast
  ring

theorem continuousOn_quantile_gaussianReal :
    ContinuousOn (gaussianReal 0 1).quantile (Ioo 0 1) :=
  Measure.continuousOn_quantile _ ((strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)

/-- The derivative of the Gaussian quantile function is `1 / I`. -/
theorem hasDerivAt_quantile_gaussianReal {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (gaussianReal 0 1).quantile (gaussianProfile u)⁻¹ u :=
  HasDerivAt.of_local_left_inverse
    (continuousOn_quantile_gaussianReal.continuousAt (isOpen_Ioo.mem_nhds hu))
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero _) (gaussianProfile_ne_zero u)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ hy => cdf_quantile_gaussianReal hy)

/-- The derivative of the profile is `-Φ⁻¹`. -/
theorem hasDerivAt_gaussianProfile {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt gaussianProfile (-(gaussianReal 0 1).quantile u) u := by
  have h := (hasDerivAt_gaussianPDFReal_zero_one ((gaussianReal 0 1).quantile u)).comp u
    (hasDerivAt_quantile_gaussianReal hu)
  refine h.congr_deriv ?_
  change _ * gaussianProfile u * _ = _
  rw [mul_assoc, mul_inv_cancel₀ (gaussianProfile_ne_zero u), mul_one]

/-- The second derivative of the profile is `-1 / I`. -/
theorem deriv_deriv_gaussianProfile {u : ℝ} (hu : u ∈ Ioo 0 1) :
    deriv (deriv gaussianProfile) u = -(gaussianProfile u)⁻¹ := by
  have h : deriv gaussianProfile =ᶠ[nhds u] fun v => -(gaussianReal 0 1).quantile v :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv =>
      (hasDerivAt_gaussianProfile hv).deriv
  rw [h.deriv_eq]
  exact (hasDerivAt_quantile_gaussianReal hu).neg.deriv

theorem continuousOn_gaussianProfile : ContinuousOn gaussianProfile (Ioo 0 1) :=
  fun _ hu => (hasDerivAt_gaussianProfile hu).continuousAt.continuousWithinAt

/-- The profile is twice continuously differentiable on the open unit interval. -/
theorem contDiffAt_gaussianProfile {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ContDiffAt ℝ 2 gaussianProfile u := by
  have h1 : ContDiffOn ℝ 1 (gaussianReal 0 1).quantile (Ioo 0 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun v hv => (hasDerivAt_quantile_gaussianReal
      hv).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
    exact (continuousOn_gaussianProfile.inv₀ fun v _ => gaussianProfile_ne_zero v).congr
      fun v hv => (hasDerivAt_quantile_gaussianReal hv).deriv
  have h2 : ContDiffOn ℝ 2 gaussianProfile (Ioo 0 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun v hv => (hasDerivAt_gaussianProfile hv).differentiableAt.differentiableWithinAt,
      by simp, h1.neg.congr fun v hv => (hasDerivAt_gaussianProfile hv).deriv⟩
  exact h2.contDiffAt (isOpen_Ioo.mem_nhds hu)

/-- **The Gaussian tail.** `1 - Φ t ≤ exp (-t² / 2) / 2` for `t ≥ 0`. -/
theorem one_sub_cdf_gaussianReal_le {t : ℝ} (ht : 0 ≤ t) :
    1 - cdf (gaussianReal 0 1) t ≤ Real.exp (-t ^ 2 / 2) / 2 := by
  have h1 : ∀ s ∈ Ioi (0 : ℝ),
      gaussianPDFReal (-t) 1 s ≤ Real.exp (-t ^ 2 / 2) * gaussianPDFReal 0 1 s := fun s hs => by
    rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h2 := mul_nonneg ht (le_of_lt hs)
    push_cast
    linarith [show -(s - -t) ^ 2 / (2 * 1) = -t ^ 2 / 2 + -(s - 0) ^ 2 / (2 * 1) - t * s by ring]
  have h3 := setIntegral_mono_on (integrable_gaussianPDFReal (-t) 1).integrableOn
    ((integrable_gaussianPDFReal 0 1).const_mul (Real.exp (-t ^ 2 / 2))).integrableOn
    measurableSet_Ioi h1
  rw [integral_const_mul, integral_Ioi_gaussianPDFReal_eq_cdf _ one_ne_zero,
    integral_Ioi_gaussianPDFReal_eq_cdf _ one_ne_zero] at h3
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, sub_zero, cdf_gaussianReal_zero_one_neg,
    cdf_gaussianReal_self 0 one_ne_zero] at h3
  linarith

end TopComb
