module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Pairs of functions on the line with product at most `exp (-s t)`

Let `f` and `g` be nonnegative functions on the line with `f s * g t ≤ exp (-s t)`.

* On the half-line `(0, ∞)` the product of the integrals is at most `π / 2`. This is the
  Prékopa–Leindler inequality after the substitution `s = exp r`.
* If the centre of gravity of `f` is `0`, then the product of the integrals over the line is at most
  `2 π`. For the proof the variable of `g` is shifted by the median `m` of `g`, and `f` is
  multiplied by `exp (m s)`. This does not decrease the integral of `f`, since `exp x ≥ 1 + x`.

The module contains also a lemma on halving: if `h t x` is continuous in `t` and the sets
`{h t = 0}` have measure zero, then the measure of `{0 < h t}` takes all values between two of its
values.

## Main results

* `TopComb.setLIntegral_Ioi_mul_setLIntegral_Ioi_le`: the inequality on the half-line.
* `TopComb.exists_measure_pos_eq`: the lemma on halving.
* `TopComb.ofReal_integral_mul_lintegral_le_two_pi`: the inequality on the line.

## References

* J. Lehec, *A direct proof of the functional Santaló inequality*, C. R. Math. Acad. Sci. Paris 347
  (2009), 55–58.
-/

public section

open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology

namespace TopComb

/-! ### The half-line -/

private theorem setLIntegral_Ioi_eq (φ : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, φ x = ∫⁻ r, ENNReal.ofReal (exp r) * φ (exp r) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn φ
  rw [image_univ, range_exp, Measure.restrict_univ] at h
  rw [h]
  exact lintegral_congr fun r ↦ by rw [abs_of_pos (exp_pos r)]

private theorem setLIntegral_gaussian_Ioi {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (a * exp (-(1 / 2) * x ^ 2)) =
      ENNReal.ofReal (a * √(π / 2)) := by
  have h : ∫ x in Ioi (0 : ℝ), exp (-(1 / 2) * x ^ 2) = √(π / 2) := by
    rw [integral_gaussian_Ioi, div_eq_iff two_ne_zero,
      show π / (1 / 2) = π / 2 * 2 ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq two_pos.le]
  have h0 : ∫ x in Ioi (0 : ℝ), exp (-(1 / 2) * x ^ 2) ≠ 0 := by
    rw [h]
    exact (sqrt_pos.2 (by positivity)).ne'
  rw [← h, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((Integrable.of_integral_ne_zero h0).const_mul a) (.of_forall fun x ↦ by positivity)]

/-- **Functions on the half-line.** If `φ s * ψ t ≤ c exp (-s t)` for all `s, t > 0`, then the
product of the integrals of `φ` and `ψ` over `(0, ∞)` is at most `c π / 2`. The functions need not
be measurable. -/
theorem setLIntegral_Ioi_mul_setLIntegral_Ioi_le {φ ψ : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s t, 0 < s → 0 < t → φ s * ψ t ≤ ENNReal.ofReal (c * exp (-(s * t)))) :
    (∫⁻ s in Ioi 0, φ s) * ∫⁻ t in Ioi 0, ψ t ≤ ENNReal.ofReal (c * (π / 2)) := by
  set H : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (exp r) *
    ENNReal.ofReal (√c * exp (-(1 / 2) * exp r ^ 2)) with hH
  have hsq (r t : ℝ) : H ((1 - 1 / 2 : ℝ) • r + (1 / 2 : ℝ) • t) =
      ENNReal.ofReal (exp r * exp t * (c * exp (-(exp r * exp t)))) ^ (1 / 2 : ℝ) := by
    simp only [hH]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (exp_pos _).le, ← sqrt_eq_rpow]
    congr 1
    symm
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h1 : exp ((1 - 1 / 2 : ℝ) • r + (1 / 2 : ℝ) • t) *
        exp ((1 - 1 / 2 : ℝ) • r + (1 / 2 : ℝ) • t) = exp r * exp t := by
      rw [← exp_add, ← exp_add]
      congr 1
      simp only [smul_eq_mul]
      ring
    rw [sq, h1]
    have h2 : exp (-(1 / 2) * (exp r * exp t)) * exp (-(1 / 2) * (exp r * exp t)) =
        exp (-(exp r * exp t)) := by
      rw [← exp_add]
      congr 1
      ring
    symm
    calc _ = (exp ((1 - 1 / 2 : ℝ) • r + (1 / 2 : ℝ) • t) *
          exp ((1 - 1 / 2 : ℝ) • r + (1 / 2 : ℝ) • t)) * ((√c * √c) *
          (exp (-(1 / 2) * (exp r * exp t)) * exp (-(1 / 2) * (exp r * exp t)))) := by ring
      _ = _ := by rw [h1, h2, mul_self_sqrt hc]
  have hPL := (TauCeti.Real.hasPrekopaLeindler_volume (θ := 1 / 2) (by norm_num)
    (by norm_num)).lintegral (by norm_num) (by norm_num) (h := H)
    (f := fun r ↦ ENNReal.ofReal (exp r) * φ (exp r))
    (g := fun r ↦ ENNReal.ofReal (exp r) * ψ (exp r)) (by fun_prop) (fun r t ↦ by
      rw [hsq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_mul_mul_comm,
        ← ENNReal.ofReal_mul (exp_pos _).le,
        ENNReal.ofReal_mul (p := exp r * exp t) (by positivity)]
      exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (h _ _ (exp_pos r) (exp_pos t)))
        (by norm_num))
  have hHi : ∫⁻ r, H r = ENNReal.ofReal (√c * √(π / 2)) := by
    rw [← setLIntegral_gaussian_Ioi (sqrt_nonneg c),
      setLIntegral_Ioi_eq fun x ↦ ENNReal.ofReal (√c * exp (-(1 / 2) * x ^ 2))]
  rw [hHi, ← setLIntegral_Ioi_eq, ← setLIntegral_Ioi_eq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hPL
  have h3 := ENNReal.rpow_le_rpow hPL (zero_le_two (α := ℝ))
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, rpow_two, mul_pow, sq_sqrt hc,
    sq_sqrt (by positivity)] at h3
  exact h3

private theorem setLIntegral_Iio_eq (φ : ℝ → ℝ≥0∞) :
    ∫⁻ x in Iio 0, φ x = ∫⁻ x in Ioi 0, φ (-x) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding φ (Iio 0)
  rw [← h]
  congr 2
  ext x
  simp

theorem lintegral_eq_setLIntegral_Ioi_add (φ : ℝ → ℝ≥0∞) :
    ∫⁻ x, φ x = (∫⁻ x in Ioi 0, φ x) + ∫⁻ x in Ioi 0, φ (-x) := by
  rw [← setLIntegral_Iio_eq, ← lintegral_add_compl φ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi,
    setLIntegral_congr Iio_ae_eq_Iic]

/-! ### Halving -/

/-- **Halving.** Let `μ` be a finite measure and `h t x` continuous in the real variable `t` and
measurable in `x`, such that the sets `{x | h t x = 0}` have measure zero for `-1 ≤ t ≤ 1`. Then the
measure of `{x | 0 < h t x}` takes every value between its values for `t = -1` and `t = 1`. -/
theorem exists_measure_pos_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {h : ℝ → X → ℝ} (hc : ∀ x, Continuous fun t ↦ h t x) (hm : ∀ t, Measurable (h t))
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, μ {x | h t x = 0} = 0) {L : ℝ≥0∞}
    (hL : L ∈ uIcc (μ {x | 0 < h (-1) x}) (μ {x | 0 < h 1 x})) :
    ∃ t ∈ Icc (-1 : ℝ) 1, μ {x | 0 < h t x} = L := by
  have hcont : ContinuousOn (fun t ↦ μ {x | 0 < h t x}) (uIcc (-1) 1) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_measure_of_ae_tendsto_indicator (𝓝 t) (measurableSet_lt measurable_const (hm t))
      (fun s ↦ measurableSet_lt measurable_const (hm s)) MeasurableSet.univ (measure_ne_top _ _)
      (.of_forall fun _ ↦ subset_univ _) ?_
    have h1 : ∀ᵐ x ∂μ, h t x ≠ 0 := by
      rw [ae_iff]
      simpa using h0 t ht
    filter_upwards [h1] with x hx
    rcases hx.lt_or_gt with hx | hx
    · filter_upwards [(hc x).continuousAt.eventually_lt continuousAt_const hx] with s hs
      exact ⟨fun h2 ↦ absurd h2 hs.not_gt, fun h2 ↦ absurd h2 hx.not_gt⟩
    · filter_upwards [continuousAt_const.eventually_lt (hc x).continuousAt hx] with s hs
      exact ⟨fun _ ↦ hx, fun _ ↦ hs⟩
  obtain ⟨t, ht, htL⟩ := intermediate_value_uIcc hcont hL
  rw [uIcc_of_le (by norm_num)] at ht
  exact ⟨t, ht, htL⟩

/-- A finite measure with density on the line has a median. -/
private theorem exists_median (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h0 : μ univ ≠ 0) : ∃ m, μ (Ioi m) = μ univ / 2 ∧ μ (Iio m) = μ univ / 2 := by
  have hz (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : μ {x | t + (1 - |t|) * x = 0} = 0 := by
    refine Set.Subsingleton.measure_zero (fun x hx y hy ↦ ?_) μ
    simp only [mem_ofPred_eq] at hx hy
    have h1 : 1 - |t| ≠ 0 := by
      intro h1
      rw [h1, zero_mul, add_zero] at hx
      rw [hx] at h1
      norm_num at h1
    exact mul_left_cancel₀ h1 (by linarith)
  obtain ⟨t, ht, htL⟩ := exists_measure_pos_eq μ (h := fun t x ↦ t + (1 - |t|) * x)
    (fun x ↦ by fun_prop) (fun t ↦ by fun_prop) hz (L := μ univ / 2) (by
      rw [uIcc_of_le] <;> norm_num [ENNReal.half_le_self])
  have hhalf : μ univ / 2 ≠ μ univ := (ENNReal.half_lt_self h0 (measure_ne_top _ _)).ne
  have hhalf0 : μ univ / 2 ≠ 0 := (ENNReal.half_pos h0).ne'
  have ht1 : 0 < 1 - |t| := by
    rw [sub_pos]
    refine lt_of_le_of_ne (abs_le.2 ht) fun h1 ↦ ?_
    simp only [h1, sub_self, zero_mul, add_zero] at htL
    by_cases h2 : 0 < t
    · rw [show {x : ℝ | 0 < t} = univ by simp [h2]] at htL
      exact hhalf htL.symm
    · rw [show {x : ℝ | 0 < t} = ∅ by simp [h2]] at htL
      exact hhalf0 (by simpa using htL.symm)
  have hset : {x | 0 < t + (1 - |t|) * x} = Ioi (-t / (1 - |t|)) := by
    ext x
    rw [mem_ofPred_eq, mem_Ioi, div_lt_iff₀ ht1]
    constructor <;> intro h <;> linarith
  rw [hset] at htL
  refine ⟨_, htL, ?_⟩
  have h2 := measure_add_measure_compl (μ := μ) (measurableSet_Ioi (a := -t / (1 - |t|)))
  rw [compl_Ioi, ← measure_congr Iio_ae_eq_Iic, htL] at h2
  refine (ENNReal.add_right_inj (ENNReal.div_ne_top (measure_ne_top μ univ) two_ne_zero)).1 ?_
  rw [h2, ENNReal.add_halves]

/-! ### The line -/

theorem ofReal_integral_le_lintegral_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h := eNorm_integral_le_lintegral_eNorm (μ := μ) f
  simpa only [Real.eNorm_of_nonneg (integral_nonneg hf), Real.eNorm_of_nonneg (hf _)] using h

/-- Multiplication by an exponential function does not decrease the integral of a nonnegative
function on the line with centre of gravity `0`. -/
private theorem ofReal_integral_le_lintegral_exp {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) (hxi : Integrable fun x ↦ x * f x) (hx : ∫ x, x * f x = 0) (m : ℝ) :
    ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x * exp (m * x)) := by
  have h1 : ∫ x, f x = ∫ x, (f x + m * (x * f x)) := by
    rw [integral_add hfi (hxi.const_mul m), integral_const_mul, hx, mul_zero, add_zero]
  have h2 : Integrable fun x ↦ f x + m * (x * f x) := hfi.add (hxi.const_mul m)
  rw [h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part h2]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    (ENNReal.ofReal_toReal_le.trans (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_))
  have h3 := mul_le_mul_of_nonneg_left (add_one_le_exp (m * x)) (hf x)
  linarith

/-- **The functional inequality of Santaló type on the line.** Let `f` be a nonnegative integrable
function on the line with centre of gravity `0`, and let `g` be a function with
`f x * g y ≤ exp (-x y)`. Then `∫ f * ∫ g ≤ 2 π`. The function `g` need not be measurable. -/
theorem ofReal_integral_mul_lintegral_le_two_pi {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞} (hf : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) (hxi : Integrable fun x ↦ x * f x) (hx : ∫ x, x * f x = 0)
    (h : ∀ x y, ENNReal.ofReal (f x) * g y ≤ ENNReal.ofReal (exp (-(x * y)))) :
    ENNReal.ofReal (∫ x, f x) * ∫⁻ y, g y ≤ ENNReal.ofReal (2 * π) := by
  by_cases hf0 : ∀ x, f x = 0
  · simp [hf0]
  push Not at hf0
  obtain ⟨x₀, hx₀⟩ := hf0
  have hx₀' : 0 < f x₀ := (hf x₀).lt_of_ne' hx₀
  have hgt (y : ℝ) : g y ≠ ⊤ := by
    intro hy
    have h1 := h x₀ y
    rw [hy, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx₀').ne'] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
  -- It is enough to consider functions `g` with finite integral.
  suffices key : ∀ k : ℝ → ℝ≥0, Measurable k → (∀ y, k y ≤ g y) → ∫⁻ y, k y ≠ ⊤ →
      ENNReal.ofReal (∫ x, f x) * ∫⁻ y, k y ≤ ENNReal.ofReal (2 * π) by
    refine ENNReal.mul_le_of_forall_lt fun a ha b hb ↦ ?_
    have h1 : ∫⁻ y, g y = ∫⁻ y, ((g y).toNNReal : ℝ≥0∞) :=
      lintegral_congr fun y ↦ (ENNReal.coe_toNNReal (hgt y)).symm
    rw [h1] at hb
    obtain ⟨k, hk, hk1, hk2⟩ := exists_lt_lintegral_simpleFunc_of_lt_lintegral hb
    refine (mul_le_mul' ha.le hk2.le).trans (key k k.measurable (fun y ↦ ?_) hk1.ne)
    exact (ENNReal.coe_le_coe.2 (hk y)).trans (ENNReal.coe_toNNReal (hgt y)).le
  intro k hk hkg hkt
  set μ : Measure ℝ := volume.withDensity fun y ↦ (k y : ℝ≥0∞) with hμ
  have hkm : Measurable fun y ↦ (k y : ℝ≥0∞) := by fun_prop
  have hμu : μ univ = ∫⁻ y, k y := by rw [hμ, withDensity_apply _ .univ, Measure.restrict_univ]
  have : IsFiniteMeasure μ := ⟨by rw [hμu]; exact hkt.lt_top⟩
  rw [← hμu]
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · simp [h0]
  obtain ⟨m, hm1, hm2⟩ := exists_median μ h0
  rw [hμ, withDensity_apply _ measurableSet_Ioi, ← hμ] at hm1
  rw [hμ, withDensity_apply _ measurableSet_Iio, ← hμ] at hm2
  have hs (S : Set ℝ) : ∫⁻ y in (fun y ↦ m + y) ⁻¹' S, (k (m + y) : ℝ≥0∞) = ∫⁻ y in S, k y :=
    (measurePreserving_add_left volume m).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft m) (fun y ↦ (k y : ℝ≥0∞)) S
  have h1 : ∫⁻ y in Ioi 0, (k (m + y) : ℝ≥0∞) = μ univ / 2 := by
    rw [← hm1, ← hs]
    simp
  have h2 : ∫⁻ y in Ioi 0, (k (m + -y) : ℝ≥0∞) = μ univ / 2 := by
    rw [← hm2, ← hs, ← setLIntegral_Iio_eq fun y ↦ (k (m + y) : ℝ≥0∞)]
    simp
  have hb (x y : ℝ) : ENNReal.ofReal (f x * exp (m * x)) * k (m + y) ≤
      ENNReal.ofReal (1 * exp (-(x * y))) := by
    calc ENNReal.ofReal (f x * exp (m * x)) * k (m + y)
        ≤ ENNReal.ofReal (f x * exp (m * x)) * g (m + y) := by gcongr; exact hkg _
      _ = ENNReal.ofReal (exp (m * x)) * (ENNReal.ofReal (f x) * g (m + y)) := by
          rw [mul_comm (f x), ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
      _ ≤ ENNReal.ofReal (exp (m * x)) * ENNReal.ofReal (exp (-(x * (m + y)))) := by
          gcongr
          exact h _ _
      _ = ENNReal.ofReal (1 * exp (-(x * y))) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, one_mul]
          congr 2
          ring
  have h3 := setLIntegral_Ioi_mul_setLIntegral_Ioi_le zero_le_one fun x y _ _ ↦ hb x y
  have h4 := setLIntegral_Ioi_mul_setLIntegral_Ioi_le (φ := fun x ↦
    ENNReal.ofReal (f (-x) * exp (m * (-x)))) (ψ := fun y ↦ k (m + -y)) zero_le_one
    fun x y _ _ ↦ by simpa using hb (-x) (-y)
  rw [h1] at h3
  rw [h2] at h4
  calc ENNReal.ofReal (∫ x, f x) * μ univ
      ≤ (∫⁻ x, ENNReal.ofReal (f x * exp (m * x))) * μ univ := by
        gcongr
        exact ofReal_integral_le_lintegral_exp hf hfi hxi hx m
    _ = 2 * (((∫⁻ x in Ioi 0, ENNReal.ofReal (f x * exp (m * x))) * (μ univ / 2)) +
          (∫⁻ x in Ioi 0, ENNReal.ofReal (f (-x) * exp (m * (-x)))) * (μ univ / 2)) := by
        rw [lintegral_eq_setLIntegral_Ioi_add, ← add_mul, mul_left_comm,
          ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    _ ≤ 2 * (ENNReal.ofReal (1 * (π / 2)) + ENNReal.ofReal (1 * (π / 2))) := by gcongr
    _ = ENNReal.ofReal (2 * π) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
        congr 2
        ring

end TopComb
