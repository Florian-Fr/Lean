module

public import TopComb.CubeSlicing.GaussianAverages
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.ZetaValues

/-!
# Ball's integral inequality

For every real `s ≥ 2` the function `t ↦ sinc (π t) = sin (π t) / (π t)` satisfies
`∫ |sinc (π t)|^s dt ≤ √(2 / s)`.

The right-hand side is the integral of `exp (-π t² / 2)^s`. Let `f t = sinc (π t)²` and
`g t = exp (-π t²)`. The power `u ↦ u^p` with `p = s / 2 > 1` is a mixture of the functions
`u ↦ (u - c)⁺`, `c > 0`, with nonnegative weights. Hence it is enough to compare `∫ (f - c)⁺` with
`∫ (g - c)⁺` for every `c > 0`.

* For `c ≥ 1/16` one has `(f - c)⁺ ≤ (g - c)⁺` at every point: `f ≤ g` on `[-1, 1]` by Euler's
  product for the sine, and `f ≤ 1/16` elsewhere.
* For `c = y²` with `y < 1/4` one uses `∫ f ≤ 1 = ∫ g` and `∫ min g c ≤ ∫ min f c`. The last
  inequality follows from the bounds `∫_0^∞ min f y² ≥ y² (1 / (π y) - 1 / (4 π))` and
  `∫_0^∞ min g y² ≤ y² (T + 1 / (2 π T))`, `exp (-π T²) = y²`.

The comparison replaces the count of the sign changes of the difference of the distribution
functions in the proof by Nazarov and Podkorytov.

## Main results

* `TopComb.CubeSlicing.lintegral_abs_sinc_rpow_le`: Ball's integral inequality.
* `TopComb.CubeSlicing.integral_abs_sinc_rpow_le`: the same for the Bochner integral, with the
  integrability.

## References

* K. Ball, *Cube slicing in ℝⁿ*, Proc. Amer. Math. Soc. 97 (1986), 465–473
* F. L. Nazarov, A. N. Podkorytov, *Ball, Haagerup, and distribution functions*, in: Complex
  Analysis, Operators, and Related Topics, Oper. Theory Adv. Appl. 113 (2000), 247–267
-/

public section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace TopComb.CubeSlicing

/-! ### Pointwise bounds -/

/-- On `[-1, 1]` the function `sinc (π t)` lies below `exp (-π t² / 2)`. -/
theorem abs_sinc_le_exp {t : ℝ} (ht : |t| ≤ 1) : |sinc (π * t)| ≤ exp (-π / 2 * t ^ 2) := by
  wlog h0 : 0 ≤ t generalizing t
  · have := this (t := -t) (by simpa using ht) (by linarith)
    simpa using this
  rcases h0.eq_or_lt with rfl | h0
  · simp
  rw [abs_of_pos h0] at ht
  have h1 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2) atTop
      (𝓝 (π ^ 2 / 6)) := by
    have := hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n ↦ ?_
    simp [Finset.sum_range_succ']
  have h2 : sin (π * t) ≤ π * t * exp (-t ^ 2 * (π ^ 2 / 6)) := by
    refine le_of_tendsto_of_tendsto' (tendsto_euler_sin_prod t)
      (((continuous_exp.tendsto _).comp (h1.const_mul (-t ^ 2))).const_mul (π * t)) fun n ↦ ?_
    simp only [Function.comp_apply, Finset.mul_sum, exp_sum]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_)
      (by positivity)
    · have : t ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        gcongr
        linarith
      linarith
    · have := add_one_le_exp (-t ^ 2 * (1 / ((j : ℝ) + 1) ^ 2))
      convert! this using 1
      ring
  have h3 : 0 < π * t := by positivity
  have h4 : 0 ≤ sin (π * t) := sin_nonneg_of_nonneg_of_le_pi h3.le (by nlinarith [pi_pos])
  rw [sinc_of_ne_zero h3.ne', abs_of_nonneg (by positivity), div_le_iff₀ h3, mul_comm (exp _)]
  refine h2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) h3.le)
  nlinarith [pi_gt_three, mul_pos (mul_pos pi_pos (sub_pos.2 pi_gt_three)) (pow_pos h0 2)]

/-- Outside of `[-1, 1]` the absolute value of `sinc (π t)` is at most `1/4`. -/
theorem abs_sinc_le_quarter {t : ℝ} (ht : 1 ≤ |t|) : |sinc (π * t)| ≤ 1 / 4 := by
  wlog h0 : 0 ≤ t generalizing t
  · have := this (t := -t) (by simpa using ht) (by linarith)
    simpa using this
  rw [abs_of_nonneg h0] at ht
  have h3 : 0 < π * t := by positivity
  rw [sinc_of_ne_zero h3.ne', abs_div, abs_of_pos h3, div_le_iff₀ h3]
  rcases le_total (4 / π) t with h | h
  · rw [div_le_iff₀ pi_pos] at h
    linarith [abs_sin_le_one (π * t)]
  · rw [le_div_iff₀ pi_pos] at h
    have h1 : |sin (π * t)| = |sin (π * (t - 1))| := by
      rw [show π * t = π * (t - 1) + π by ring, sin_add_pi, abs_neg]
    have h2 : |sin (π * (t - 1))| ≤ |π * (t - 1)| := abs_sin_le_abs
    rw [abs_of_nonneg (mul_nonneg pi_pos.le (by linarith : 0 ≤ t - 1))] at h2
    rw [h1]
    nlinarith [pi_gt_three]

/-! ### The truncated functions -/

private theorem integrable_min_sinc {c : ℝ} (hc : 0 < c) :
    Integrable fun t ↦ min (sinc (π * t) ^ 2) c := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun t ↦ by positivity)]
  exact (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt
    (lintegral_sinc_sq_le.trans_lt ENNReal.one_lt_top)

private theorem integrable_gauss : Integrable fun t : ℝ ↦ exp (-π * t ^ 2) :=
  integrable_exp_neg_mul_sq pi_pos

private theorem integrable_min_gauss {c : ℝ} (hc : 0 < c) :
    Integrable fun t ↦ min (exp (-π * t ^ 2)) c := by
  refine integrable_gauss.mono' (by fun_prop) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact min_le_left _ _

/-- The lower bound for the integral of the truncated function `min (sinc (π t)²) y²`. -/
private theorem le_integral_min_sinc {y : ℝ} (hy : 0 < y) :
    y ^ 2 * (1 / (π * y) - 1 / (4 * π)) ≤ ∫ t in Ioi (0 : ℝ), min (sinc (π * t) ^ 2) (y ^ 2) := by
  set A := 1 / (π * y) with hA
  have hA0 : 0 < A := by positivity
  have hyA : y = 1 / (π * A) := by rw [hA]; field_simp
  have hint := integrable_min_sinc (pow_pos hy 2)
  have hcont : Continuous fun t ↦ min (sinc (π * t) ^ 2) (y ^ 2) := by fun_prop
  -- the part up to `A`
  have h1 : y ^ 2 * (A / 2 - sin (2 * π * A) / (4 * π)) ≤
      ∫ t in (0 : ℝ)..A, min (sinc (π * t) ^ 2) (y ^ 2) := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ y ^ 2 * (t / 2 - sin (2 * π * t) / (4 * π)))
        (y ^ 2 * sin (π * t) ^ 2) t := by
      have h := ((hasDerivAt_id t).div_const 2).sub
        ((((hasDerivAt_id t).const_mul (2 * π)).sin).div_const (4 * π))
      convert! h.const_mul (y ^ 2) using 1
      rw [sin_sq_eq_half_sub]
      simp only [id]
      rw [show 2 * (π * t) = 2 * π * t by ring]
      field_simp
      ring
    have := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hA0.le
      (by fun_prop) (fun t _ ↦ (hd t).hasDerivWithinAt)
      (hcont.integrableOn_Icc) (fun t ht ↦ ?_)
    · simpa using this
    · have ht0 : 0 < π * t := mul_pos pi_pos ht.1
      have h3 : y * (π * t) ≤ 1 := by
        rw [hyA, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        exact mul_le_mul_of_nonneg_left ht.2.le pi_pos.le
      refine le_min ?_ (mul_le_of_le_one_right (by positivity) (sin_sq_le_one _))
      rw [sinc_of_ne_zero ht0.ne', div_pow, le_div_iff₀ (by positivity)]
      have h4 : (y * (π * t)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
      nlinarith [sq_nonneg (sin (π * t))]
  -- the part from `A` to `B`
  have h2 (B : ℝ) (hB : A ≤ B) : y ^ 2 * (A / 2 + sin (2 * π * A) / (4 * π) - 1 / (4 * π)) -
      1 / (2 * π ^ 2) * (1 / B) ≤ ∫ t in A..B, min (sinc (π * t) ^ 2) (y ^ 2) := by
    have hd (t : ℝ) (ht : 0 < t) : HasDerivAt
        (fun t ↦ 1 / π ^ 2 * (-(1 / (2 * t)) + (1 - sin (2 * π * t)) / (4 * π * t ^ 2)))
        (1 / π ^ 2 * (sin (π * t) ^ 2 / t ^ 2 - (1 - sin (2 * π * t)) / (2 * π * t ^ 3))) t := by
      have h3 := (((hasDerivAt_id t).const_mul 2).fun_inv (by simpa using ht.ne')).neg
      have h4 := (((((hasDerivAt_id t).const_mul (2 * π)).sin).const_sub 1).div
        ((hasDerivAt_pow 2 t).const_mul (4 * π)) (by positivity))
      have h5 := (h3.add h4).const_mul (1 / π ^ 2)
      simp only [one_div]
      simp only [id, one_div] at h5
      convert! h5 using 1
      rw [sin_sq_eq_half_sub, show 2 * (π * t) = 2 * π * t by ring]
      field_simp
      ring
    have hpos {t : ℝ} (ht : t ∈ Icc A B) : 0 < t := hA0.trans_le ht.1
    have := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hB
      (fun t ht ↦ (hd t (hpos ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (hpos (Ioo_subset_Icc_self ht))).hasDerivWithinAt)
      (hcont.integrableOn_Icc) (fun t ht ↦ ?_)
    · refine le_trans ?_ this
      have hB0 : 0 < B := hA0.trans_le hB
      have h5 : 0 ≤ (1 - sin (2 * π * B)) / (4 * π * B ^ 2) :=
        div_nonneg (by linarith [sin_le_one (2 * π * B)]) (by positivity)
      have h6 : 0 ≤ 1 / π ^ 2 * ((1 - sin (2 * π * B)) / (4 * π * B ^ 2)) := by positivity
      rw [hyA]
      have h7 : (1 / (π * A)) ^ 2 * (A / 2 + sin (2 * π * A) / (4 * π) - 1 / (4 * π)) =
        -(1 / π ^ 2 * (-(1 / (2 * A)) + (1 - sin (2 * π * A)) / (4 * π * A ^ 2))) := by
        field_simp
        ring
      have h8 : 1 / (2 * π ^ 2) * (1 / B) = 1 / π ^ 2 * (1 / (2 * B)) := by
        field_simp
      rw [h7, h8]
      linarith
    · have ht0 : 0 < t := hpos (Ioo_subset_Icc_self ht)
      have h3 : 0 ≤ (1 - sin (2 * π * t)) / (2 * π * t ^ 3) :=
        div_nonneg (by linarith [sin_le_one (2 * π * t)]) (by positivity)
      have h4 : sinc (π * t) ^ 2 = 1 / π ^ 2 * (sin (π * t) ^ 2 / t ^ 2) := by
        rw [sinc_of_ne_zero (by positivity)]
        field_simp
      have h5 : sinc (π * t) ^ 2 ≤ y ^ 2 := by
        rw [h4, hyA, div_pow, mul_pow, one_pow, div_mul_div_comm, one_mul]
        have := ht.1.le
        gcongr
        exact sin_sq_le_one _
      rw [min_eq_left h5, h4]
      have : 0 ≤ 1 / π ^ 2 := by positivity
      nlinarith [mul_nonneg this h3]
  have h3 (B : ℝ) (hB : A ≤ B) : y ^ 2 * (A - 1 / (4 * π)) - 1 / (2 * π ^ 2) * (1 / B) ≤
      ∫ t in Ioi (0 : ℝ), min (sinc (π * t) ^ 2) (y ^ 2) := by
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 A) (hcont.intervalIntegrable (μ := volume) A B)
    have h5 : ∫ t in (0 : ℝ)..B, min (sinc (π * t) ^ 2) (y ^ 2) ≤
        ∫ t in Ioi (0 : ℝ), min (sinc (π * t) ^ 2) (y ^ 2) := by
      rw [intervalIntegral.integral_of_le (hA0.le.trans hB)]
      exact setIntegral_mono_set hint.integrableOn (.of_forall fun t ↦ by positivity)
        Ioc_subset_Ioi_self.eventuallySubset
    linarith [h1, h2 B hB]
  have h4 : Tendsto (fun B : ℝ ↦ y ^ 2 * (A - 1 / (4 * π)) - 1 / (2 * π ^ 2) * (1 / B)) atTop
      (𝓝 (y ^ 2 * (A - 1 / (4 * π)) - 1 / (2 * π ^ 2) * 0)) := by
    simp only [one_div (_ : ℝ)]
    exact (tendsto_inv_atTop_zero.const_mul _).const_sub _
  rw [mul_zero, sub_zero] at h4
  exact le_of_tendsto h4 ((eventually_ge_atTop A).mono h3)

/-- The upper bound for the integral of the truncated Gaussian. -/
private theorem integral_min_gauss_le {y T : ℝ} (hT : 0 < T) (hy : y ^ 2 = exp (-π * T ^ 2)) :
    ∫ t in Ioi (0 : ℝ), min (exp (-π * t ^ 2)) (y ^ 2) ≤ y ^ 2 * (T + 1 / (2 * π * T)) := by
  have hy0 : 0 < y ^ 2 := hy ▸ exp_pos _
  have hint := integrable_min_gauss hy0
  rw [← Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint.integrableOn hint.integrableOn, mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∫ t in Ioc (0 : ℝ) T, y ^ 2 :=
          setIntegral_mono hint.integrableOn (by simp) fun t ↦ min_le_right _ _
      _ = _ := by simp [hT.le, mul_comm]
  · have hd (t : ℝ) : HasDerivAt (fun t ↦ -(1 / (2 * π * T)) * exp (-π * t ^ 2))
        (t / T * exp (-π * t ^ 2)) t := by
      have h := (((hasDerivAt_pow 2 t).const_mul (-π)).exp).const_mul (-(1 / (2 * π * T)))
      convert! h using 1
      field_simp
      norm_num
      ring
    have hpos (t : ℝ) (ht : t ∈ Ioi T) : 0 ≤ t / T * exp (-π * t ^ 2) := by
      have : 0 < t := hT.trans ht
      positivity
    have hlim : Tendsto (fun t ↦ -(1 / (2 * π * T)) * exp (-π * t ^ 2)) atTop (𝓝 0) := by
      have h := (tendsto_exp_atBot.comp ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop_of_neg
        (neg_lt_zero.2 pi_pos))).const_mul (-(1 / (2 * π * T)))
      rw [mul_zero] at h
      exact h
    have h1 := integral_Ioi_of_hasDerivAt_of_nonneg (hd T).continuousAt.continuousWithinAt
      (fun t _ ↦ hd t) hpos hlim
    have h2 := integrableOn_Ioi_deriv_of_nonneg (hd T).continuousAt.continuousWithinAt
      (fun t _ ↦ hd t) hpos hlim
    calc _ ≤ ∫ t in Ioi T, t / T * exp (-π * t ^ 2) := by
          refine setIntegral_mono_on hint.integrableOn h2 measurableSet_Ioi fun t ht ↦ ?_
          refine (min_le_left _ _).trans (le_mul_of_one_le_left (exp_pos _).le ?_)
          exact (one_le_div hT).2 (le_of_lt ht)
      _ = _ := by rw [h1, hy]; ring

/-- The numerical comparison of the two bounds. -/
private theorem add_inv_le {x T : ℝ} (hT : 0 < T) (hx : x = π / 2 * T ^ 2) (h4 : 4 ≤ exp x) :
    T + 1 / (2 * π * T) ≤ exp x / π - 1 / (4 * π) := by
  have hlog : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have h1 : 1.386 ≤ x := by
    have := (log_le_iff_le_exp (by norm_num)).2 h4
    linarith [log_two_gt_d9]
  have h2 : 4 * (1 + x - 1.3863) ≤ exp x := by
    have := add_one_le_exp (x - log 4)
    rw [exp_sub, exp_log (by norm_num), le_div_iff₀ (by norm_num)] at this
    linarith [log_two_lt_d9]
  have h3 : 0.9 ≤ T := by
    by_contra! h
    have : T ^ 2 < 0.81 := by nlinarith
    nlinarith [pi_lt_d2, pi_pos]
  have h5 : 1 / (2 * T) ≤ 0.56 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h6 : π * T ≤ π / 3 * x + 1.5 := by
    rw [hx]
    nlinarith [sq_nonneg (π * T - 3)]
  have h7 : π * T + 1 / (2 * T) ≤ exp x - 1 / 4 := by
    nlinarith [pi_lt_d2]
  have h8 : T + 1 / (2 * π * T) = (π * T + 1 / (2 * T)) / π := by field_simp
  have h9 : exp x / π - 1 / (4 * π) = (exp x - 1 / 4) / π := by field_simp
  rw [h8, h9]
  exact div_le_div_of_nonneg_right h7 pi_pos.le

private theorem integral_min_le {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 16) :
    ∫ t, min (exp (-π * t ^ 2)) c ≤ ∫ t, min (sinc (π * t) ^ 2) c := by
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ c = y ^ 2 := ⟨√c, sqrt_pos.2 hc, (sq_sqrt hc.le).symm⟩
  have hy4 : y < 1 / 4 := by nlinarith
  have hlog : 0 < -log y := neg_pos.2 (log_neg hy (by linarith))
  set T := √(2 / π * -log y) with hT
  have hT0 : 0 < T := sqrt_pos.2 (by positivity)
  have hT2 : T ^ 2 = 2 / π * -log y := sq_sqrt (by positivity)
  have hx : -log y = π / 2 * T ^ 2 := by rw [hT2]; field_simp
  have hex : exp (-log y) = 1 / y := by rw [exp_neg, exp_log hy, one_div]
  have h1 : y ^ 2 = exp (-π * T ^ 2) := by
    rw [show -π * T ^ 2 = log y + log y by linarith, exp_add, exp_log hy, sq]
  have h2 := add_inv_le hT0 hx (by rw [hex, le_div_iff₀ hy]; linarith)
  have h3 : (fun t : ℝ ↦ min (exp (-π * t ^ 2)) (y ^ 2)) =
      fun t ↦ (fun t ↦ min (exp (-π * t ^ 2)) (y ^ 2)) |t| := by
    ext t
    simp
  have h4 : (fun t : ℝ ↦ min (sinc (π * t) ^ 2) (y ^ 2)) =
      fun t ↦ (fun t ↦ min (sinc (π * t) ^ 2) (y ^ 2)) |t| := by
    ext t
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  rw [h3, h4, integral_comp_abs (f := fun t ↦ min (exp (-π * t ^ 2)) (y ^ 2)),
    integral_comp_abs (f := fun t ↦ min (sinc (π * t) ^ 2) (y ^ 2))]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  refine (integral_min_gauss_le hT0 h1).trans (le_trans ?_ (le_integral_min_sinc hy))
  refine mul_le_mul_of_nonneg_left (h2.trans (le_of_eq ?_)) (by positivity)
  rw [hex, div_div, mul_comm y]

/-! ### The comparison of truncations -/

private theorem lintegral_sub_le {c : ℝ} (hc : 0 < c) :
    ∫⁻ t, ENNReal.ofReal (sinc (π * t) ^ 2 - c) ≤ ∫⁻ t, ENNReal.ofReal (exp (-π * t ^ 2) - c) := by
  rcases le_or_gt (1 / 16) c with h | h
  · refine lintegral_mono fun t ↦ ?_
    rcases le_total |t| 1 with ht | ht
    · refine ENNReal.ofReal_le_ofReal (sub_le_sub_right ?_ c)
      calc sinc (π * t) ^ 2 = |sinc (π * t)| ^ 2 := (sq_abs _).symm
        _ ≤ exp (-π / 2 * t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_exp ht) 2
        _ = _ := by
          rw [← exp_nat_mul]
          congr 1
          push_cast
          ring
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_quarter ht) 2
      rw [sq_abs] at h1
      rw [ENNReal.ofReal_of_nonpos (by linarith)]
      exact zero_le
  · have hsplit (u : ℝ) (hu : 0 ≤ u) :
        ENNReal.ofReal (u - c) + ENNReal.ofReal (min u c) = ENNReal.ofReal u := by
      rcases le_total u c with h1 | h1
      · rw [ENNReal.ofReal_of_nonpos (by linarith), min_eq_left h1, zero_add]
      · rw [min_eq_right h1, ← ENNReal.ofReal_add (by linarith) hc.le, sub_add_cancel]
    have h1 : (∫⁻ t, ENNReal.ofReal (sinc (π * t) ^ 2 - c)) +
        ∫⁻ t, ENNReal.ofReal (min (sinc (π * t) ^ 2) c) ≤ 1 := by
      rw [← lintegral_add_left (by fun_prop)]
      simp only [hsplit _ (sq_nonneg _)]
      exact lintegral_sinc_sq_le
    have h2 : (∫⁻ t, ENNReal.ofReal (exp (-π * t ^ 2) - c)) +
        ∫⁻ t, ENNReal.ofReal (min (exp (-π * t ^ 2)) c) = 1 := by
      rw [← lintegral_add_left (by fun_prop)]
      simp only [hsplit _ (exp_pos _).le]
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_gauss
        (.of_forall fun t ↦ (exp_pos _).le), integral_gaussian, div_self pi_ne_zero, sqrt_one,
        ENNReal.ofReal_one]
    have h3 : ∫⁻ t, ENNReal.ofReal (min (exp (-π * t ^ 2)) c) ≤
        ∫⁻ t, ENNReal.ofReal (min (sinc (π * t) ^ 2) c) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_min_gauss hc)
        (.of_forall fun t ↦ by positivity),
        ← ofReal_integral_eq_lintegral_ofReal (integrable_min_sinc hc)
        (.of_forall fun t ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (integral_min_le hc h)
    have h4 : ∫⁻ t, ENNReal.ofReal (min (exp (-π * t ^ 2)) c) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (h2 ▸ le_add_self)
    refine ENNReal.le_of_add_le_add_right h4 ?_
    rw [h2]
    exact (add_le_add_right h3 _).trans h1

/-- For `p > 1` the function `u ↦ u^p` is a mixture of the functions `u ↦ (u - c)⁺`. -/
private theorem ofReal_rpow_eq {p u : ℝ} (hp : 1 < p) (hu : 0 ≤ u) :
    ENNReal.ofReal (u ^ p) = ∫⁻ c in Ioi (0 : ℝ),
      ENNReal.ofReal (p * (p - 1) * c ^ (p - 2)) * ENNReal.ofReal (u - c) := by
  have h1 : ∫⁻ c in Ioi (0 : ℝ), ENNReal.ofReal (p * (p - 1) * c ^ (p - 2)) *
      ENNReal.ofReal (u - c) = ∫⁻ c in Ioc 0 u, ENNReal.ofReal
        (p * (p - 1) * (u * c ^ (p - 2) - c ^ (p - 1))) := by
    rw [← Ioc_union_Ioi_eq_Ioi hu, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      setLIntegral_eq_zero measurableSet_Ioi (f := fun c ↦ _ * ENNReal.ofReal (u - c)), add_zero]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun c hc ↦ ?_
      have hc0 : 0 < c := hc.1
      have hp0 : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
      rw [← ENNReal.ofReal_mul (mul_nonneg hp0 (rpow_nonneg hc0.le _)),
        show p - 1 = (p - 2) + 1 by ring, rpow_add_one hc0.ne']
      congr 1
      ring
    · intro c hc
      simp only [Pi.zero_apply]
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (le_of_lt hc)), mul_zero]
  have hi1 : IntervalIntegrable (fun c : ℝ ↦ c ^ (p - 2)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi2 : IntervalIntegrable (fun c : ℝ ↦ c ^ (p - 1)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi := ((hi1.const_mul u).sub hi2).const_mul (p * (p - 1))
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).1 hi),
    ← intervalIntegral.integral_of_le hu]
  · congr 1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi1.const_mul u) hi2,
      intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)),
      integral_rpow (.inl (by linarith)), show p - 2 + 1 = p - 1 by ring, sub_add_cancel,
      zero_rpow (by linarith), zero_rpow (by linarith), sub_zero, sub_zero]
    rcases hu.eq_or_lt with rfl | hu
    · simp [show p ≠ 0 by linarith]
    have h2 : u ^ p = u ^ (p - 1) * u := by
      rw [← rpow_add_one hu.ne', sub_add_cancel]
    have h3 : p - 1 ≠ 0 := by linarith
    have h4 : p ≠ 0 := by linarith
    rw [h2]
    field_simp
    ring
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun c hc ↦ ?_)
    have hc0 : 0 < c := hc.1
    simp only [Pi.zero_apply]
    refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) ?_
    rw [show p - 1 = (p - 2) + 1 by ring, rpow_add_one hc0.ne']
    nlinarith [hc.2, rpow_nonneg hc0.le (p - 2)]

private theorem lintegral_rpow_eq {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t, 0 ≤ f t) : ∫⁻ t, ENNReal.ofReal (f t ^ p) = ∫⁻ c in Ioi (0 : ℝ),
      ENNReal.ofReal (p * (p - 1) * c ^ (p - 2)) * ∫⁻ t, ENNReal.ofReal (f t - c) := by
  simp only [ofReal_rpow_eq hp (h0 _)]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun c ↦ lintegral_const_mul _ (by fun_prop)
  · exact Measurable.aemeasurable (by fun_prop)

/-! ### Ball's inequality -/

/-- **Ball's integral inequality.** For `s ≥ 2` the integral of `|sinc (π t)|^s` is at most
`√(2 / s)`. -/
theorem lintegral_abs_sinc_rpow_le {s : ℝ} (hs : 2 ≤ s) :
    ∫⁻ t, ENNReal.ofReal (|sinc (π * t)| ^ s) ≤ ENNReal.ofReal √(2 / s) := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using lintegral_sinc_sq_le
  have hp : 1 < s / 2 := by linarith
  have h1 (t : ℝ) : |sinc (π * t)| ^ s = (sinc (π * t) ^ 2) ^ (s / 2) := by
    rw [← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  have h2 : ∫⁻ t : ℝ, ENNReal.ofReal (exp (-π * t ^ 2) ^ (s / 2)) = ENNReal.ofReal √(2 / s) := by
    have h3 (t : ℝ) : exp (-π * t ^ 2) ^ (s / 2) = exp (-(π * (s / 2)) * t ^ 2) := by
      rw [← exp_mul]
      ring_nf
    simp only [h3]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by positivity))
      (.of_forall fun t ↦ (exp_pos _).le), integral_gaussian]
    congr 2
    field_simp
  rw [← h2]
  simp only [h1]
  rw [lintegral_rpow_eq hp (by fun_prop) fun t ↦ sq_nonneg _,
    lintegral_rpow_eq hp (by fun_prop) fun t ↦ (exp_pos _).le]
  refine setLIntegral_mono' measurableSet_Ioi fun c hc ↦ ?_
  exact mul_le_mul' le_rfl (lintegral_sub_le hc)

/-- **Ball's integral inequality** for the Bochner integral. For `s ≥ 2` the function
`|sinc (π t)|^s` is integrable with integral at most `√(2 / s)`. -/
theorem integral_abs_sinc_rpow_le {s : ℝ} (hs : 2 ≤ s) :
    Integrable (fun t ↦ |sinc (π * t)| ^ s) ∧ ∫ t, |sinc (π * t)| ^ s ≤ √(2 / s) := by
  have h0 (t : ℝ) : 0 ≤ |sinc (π * t)| ^ s := by positivity
  have h1 : Integrable fun t ↦ |sinc (π * t)| ^ s := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    exact (lintegral_abs_sinc_rpow_le hs).trans_lt ENNReal.ofReal_lt_top
  refine ⟨h1, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (sqrt_nonneg _),
    ofReal_integral_eq_lintegral_ofReal h1 (.of_forall h0)]
  exact lintegral_abs_sinc_rpow_le hs

end TopComb.CubeSlicing
