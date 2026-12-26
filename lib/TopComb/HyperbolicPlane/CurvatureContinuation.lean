module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Continuation in the curvature

The metric coefficients of the spheres, the Euclidean plane and the hyperbolic planes in polar
coordinates are the values of one function that is analytic in the curvature `κ`. An identity
between analytic functions of `κ` that holds for all spheres also holds for the hyperbolic planes.

## Main results

* `analyticOnNhd_curvatureSine`, `analyticOnNhd_curvatureCosine`: the generalized sine and cosine
  are analytic functions of the curvature.
* `eq_of_forall_pos_eq`: the principle of continuation.
* `curvatureCosine_add`: the addition formula, derived from the one for the cosine.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Remark 5.3.35.
-/

@[expose] public section

open Set
open scoped Nat

noncomputable section

namespace TopComb.HyperbolicPlane

open TauCeti

/-- An entire function with bounded coefficients `aₙ`, `|aₙ| ≤ 1 / n!`, defined by its series. -/
private theorem differentiable_tsum_pow {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1 / (n ! : ℝ)) :
    Differentiable ℂ fun z : ℂ ↦ ∑' n, a n * z ^ n := by
  intro z
  have h := Complex.differentiableOn_tsum_of_summable_norm (F := fun (n : ℕ) (w : ℂ) ↦ a n * w ^ n)
    (U := Metric.ball 0 (‖z‖ + 1)) (u := fun n ↦ (‖z‖ + 1) ^ n / (n ! : ℝ))
    (Real.summable_pow_div_factorial _) (fun n ↦ by fun_prop) Metric.isOpen_ball
    (fun n w hw ↦ by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul, norm_pow, div_eq_mul_one_div, mul_comm]
      gcongr
      exact ha n)
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

private theorem analyticOnNhd_re_tsum_pow {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1 / (n ! : ℝ)) (c : ℝ) :
    AnalyticOnNhd ℝ (fun κ : ℝ ↦ (∑' n, a n * ((κ * c : ℝ) : ℂ) ^ n).re) univ := by
  intro κ _
  have h1 : AnalyticAt ℝ (fun z : ℂ ↦ ∑' n, a n * z ^ n) ((κ * c : ℝ) : ℂ) :=
    ((differentiable_tsum_pow ha).analyticAt _).restrictScalars
  have h2 : AnalyticAt ℝ (fun κ : ℝ ↦ ((κ * c : ℝ) : ℂ)) κ :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.mul analyticAt_const)
  exact (Complex.reCLM.analyticAt _).comp (AnalyticAt.comp (f := fun κ : ℝ ↦ ((κ * c : ℝ) : ℂ))
    h1 h2)

private theorem tsum_cosine {w c : ℂ} (h : w ^ 2 = c) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ((2 * n)! : ℂ) * c ^ n = Complex.cos w := by
  rw [← (Complex.hasSum_cos w).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← h, pow_mul]
  ring

private theorem tsum_sine {w c : ℂ} (h : w ^ 2 = c) :
    w * ∑' n : ℕ, (-1 : ℂ) ^ n / ((2 * n + 1)! : ℂ) * c ^ n = Complex.sin w := by
  rw [← (Complex.hasSum_sin w).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← h, pow_succ w (2 * n), pow_mul]
  ring

private theorem curvatureCosine_eq_tsum (κ t : ℝ) :
    curvatureCosine κ t =
      (∑' n : ℕ, (-1 : ℂ) ^ n / ((2 * n)! : ℂ) * ((κ * t ^ 2 : ℝ) : ℂ) ^ n).re := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have h : (√(-κ) : ℂ) ^ 2 = -κ := by exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -κ)
    rw [curvatureCosine_of_neg hκ, tsum_cosine (w := ((√(-κ) * t : ℝ) : ℂ) * Complex.I) (by
      push_cast; rw [mul_pow, mul_pow, h, Complex.I_sq]; ring), Complex.cos_mul_I,
      Complex.cosh_ofReal_re]
  · rw [curvatureCosine_zero_left, tsum_cosine (w := 0) (by simp), Complex.cos_zero,
      Complex.one_re]
  · have h : (√κ : ℂ) ^ 2 = κ := by exact_mod_cast Real.sq_sqrt hκ.le
    rw [curvatureCosine_of_pos hκ, tsum_cosine (w := ((√κ * t : ℝ) : ℂ)) (by
      push_cast; rw [mul_pow, h]), Complex.cos_ofReal_re]

private theorem tsum_sine_zero : ∑' n : ℕ, (-1 : ℂ) ^ n / ((2 * n + 1)! : ℂ) * 0 ^ n = 1 := by
  rw [tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero]]
  simp

private theorem curvatureSine_eq_tsum (κ t : ℝ) :
    curvatureSine κ t =
      t * (∑' n : ℕ, (-1 : ℂ) ^ n / ((2 * n + 1)! : ℂ) * ((κ * t ^ 2 : ℝ) : ℂ) ^ n).re := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have h0 : √(-κ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have h : (√(-κ) : ℂ) ^ 2 = -κ := by exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -κ)
    have h1 := tsum_sine (w := ((√(-κ) * t : ℝ) : ℂ) * Complex.I) (c := ((κ * t ^ 2 : ℝ) : ℂ)) (by
      push_cast; rw [mul_pow, mul_pow, h, Complex.I_sq]; ring)
    rw [Complex.sin_mul_I, mul_right_comm] at h1
    have h2 := congrArg Complex.re (mul_right_cancel₀ Complex.I_ne_zero h1)
    rw [Complex.re_ofReal_mul, Complex.sinh_ofReal_re] at h2
    rw [curvatureSine_of_neg hκ, ← h2]
    field_simp
  · rw [curvatureSine_zero_left, zero_mul, Complex.ofReal_zero, tsum_sine_zero, Complex.one_re,
      mul_one]
  · have h0 : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
    have h : (√κ : ℂ) ^ 2 = κ := by exact_mod_cast Real.sq_sqrt hκ.le
    have h1 := tsum_sine (w := ((√κ * t : ℝ) : ℂ)) (c := ((κ * t ^ 2 : ℝ) : ℂ)) (by
      push_cast; rw [mul_pow, h])
    have h2 := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul, Complex.sin_ofReal_re] at h2
    rw [curvatureSine_of_pos hκ, ← h2]
    field_simp

private theorem norm_coeff_le {m n : ℕ} (h : n ≤ m) :
    ‖(-1 : ℂ) ^ n / (m ! : ℂ)‖ ≤ 1 / (n ! : ℝ) := by
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  gcongr

/-- The generalized cosine is an analytic function of the curvature. -/
theorem analyticOnNhd_curvatureCosine (t : ℝ) :
    AnalyticOnNhd ℝ (fun κ ↦ curvatureCosine κ t) univ := by
  simp only [curvatureCosine_eq_tsum]
  exact analyticOnNhd_re_tsum_pow (fun n ↦ norm_coeff_le (by omega)) _

/-- The generalized sine is an analytic function of the curvature. -/
theorem analyticOnNhd_curvatureSine (t : ℝ) :
    AnalyticOnNhd ℝ (fun κ ↦ curvatureSine κ t) univ := by
  simp only [curvatureSine_eq_tsum]
  exact analyticOnNhd_const.mul (analyticOnNhd_re_tsum_pow (fun n ↦ norm_coeff_le (by omega)) _)

/-- **Continuation in the curvature.** Two analytic functions of the curvature that agree for all
positive curvatures agree for all curvatures. -/
theorem eq_of_forall_pos_eq {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) (h : ∀ κ > 0, f κ = g κ) : f = g :=
  hf.eq_of_eventuallyEq hg (z₀ := 1) ((eventually_gt_nhds one_pos).mono h)

/-- The addition formula for the generalized cosine. It is derived from the formula for the spheres
by continuation in the curvature. -/
theorem curvatureCosine_add (κ s t : ℝ) :
    curvatureCosine κ (s + t) = curvatureCosine κ s * curvatureCosine κ t -
      κ * (curvatureSine κ s * curvatureSine κ t) := by
  refine congrFun (eq_of_forall_pos_eq (analyticOnNhd_curvatureCosine (s + t))
    (((analyticOnNhd_curvatureCosine s).mul (analyticOnNhd_curvatureCosine t)).sub
      (analyticOnNhd_id.mul ((analyticOnNhd_curvatureSine s).mul (analyticOnNhd_curvatureSine t))))
    fun κ hκ ↦ ?_) κ
  have h : √κ * √κ = κ := Real.mul_self_sqrt (le_of_lt hκ)
  have h0 : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  simp only [Pi.sub_apply, curvatureCosine_of_pos hκ, curvatureSine_of_pos hκ]
  rw [mul_add, Real.cos_add]
  field_simp
  linear_combination -(Real.sin (√κ * s) * Real.sin (√κ * t)) * h

end TopComb.HyperbolicPlane
