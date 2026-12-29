module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian averages of a linear form over the cube

Let `C = [-1/2, 1/2]^n` and let `∑ c_i x_i` be a linear form on `ℝ^n`. The average over `C` of the
heat kernel `t ↦ b^(-1/2) exp (-π t² / b)`, taken at `∑ c_i x_i - s`, is a smoothed value of the
density of the linear form at `s`. It has two bounds that do not depend on `b` and `s`:

* `TopComb.CubeSlicing.lintegral_heatKernel_le_inv`: it is at most `1 / |c_i|` for every `i`, by
  integration over the coordinate `x_i`.
* `TopComb.CubeSlicing.lintegral_heatKernel_le_lintegral_prod_sinc`: it is at most the integral of
  `∏ |sinc (π c_i ξ)|` over `ξ ∈ ℝ`, because the Fourier transform of the kernel is
  `exp (-π b ξ²)` and that of the uniform distribution on `C` is a product of values of `sinc`.

The two bounds together give

* `TopComb.CubeSlicing.lintegral_sinc_sq_le`: `∫ sinc (π t)² dt ≤ 1`.

## References

* K. Ball, *Cube slicing in ℝⁿ*, Proc. Amer. Math. Soc. 97 (1986), 465–473
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace TopComb.CubeSlicing

/-- The heat kernel `t ↦ b^(-1/2) exp (-π t² / b)` on the real line. -/
def heatKernel (b t : ℝ) : ℝ := (√b)⁻¹ * exp (-π / b * t ^ 2)

/-- The cube `[-1/2, 1/2]^n`. -/
def centeredCube (n : ℕ) : Set (Fin n → ℝ) := univ.pi fun _ ↦ Icc (-(1 / 2)) (1 / 2)

/-- The heat kernel is nonnegative. -/
theorem heatKernel_nonneg (b t : ℝ) : 0 ≤ heatKernel b t := by
  unfold heatKernel
  positivity

/-- The heat kernel is continuous. -/
@[fun_prop]
theorem continuous_heatKernel (b : ℝ) : Continuous (heatKernel b) := by
  unfold heatKernel
  fun_prop

/-- The heat kernel is integrable. -/
theorem integrable_heatKernel {b : ℝ} (hb : 0 < b) : Integrable (heatKernel b) := by
  have h : heatKernel b = fun t ↦ (√b)⁻¹ * exp (-(π / b) * t ^ 2) := by
    ext t
    rw [heatKernel, neg_div]
  rw [h]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul (√b)⁻¹

/-- The integral of the heat kernel is one. -/
theorem lintegral_heatKernel {b : ℝ} (hb : 0 < b) : ∫⁻ t, ENNReal.ofReal (heatKernel b t) = 1 := by
  have h1 : ∫ t, heatKernel b t = 1 := by
    simp only [heatKernel, integral_const_mul, neg_div]
    rw [integral_gaussian, div_div_cancel₀ pi_ne_zero,
      inv_mul_cancel₀ (sqrt_pos.2 hb).ne']
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun t ↦ heatKernel_nonneg b t), h1,
    ENNReal.ofReal_one]
  exact integrable_heatKernel hb

/-- The integral of the heat kernel along an affine function of slope `a ≠ 0` is `1 / |a|`. -/
theorem lintegral_heatKernel_comp {b a : ℝ} (hb : 0 < b) (ha : a ≠ 0) (r : ℝ) :
    ∫⁻ t, ENNReal.ofReal (heatKernel b (a * t + r)) = ENNReal.ofReal |a|⁻¹ := by
  have h1 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun t ↦ ENNReal.ofReal (heatKernel b t)) r
  rw [lintegral_heatKernel hb] at h1
  have hm : Measurable fun t ↦ ENNReal.ofReal (heatKernel b (t + r)) := by fun_prop
  have h2 : ∫⁻ t, ENNReal.ofReal (heatKernel b (a * t + r)) =
      ∫⁻ t, ENNReal.ofReal (heatKernel b (t + r)) ∂(volume.map (a * ·)) :=
    (lintegral_map hm (measurable_const_mul a)).symm
  rw [h2, Real.map_volume_mul_left ha, lintegral_smul_measure, h1, smul_eq_mul, mul_one, abs_inv]

private def cubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ volume.restrict (Icc (-(1 / 2)) (1 / 2))

private theorem isProb : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Icc (-(1 / 2)) (1 / 2))) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_Icc]; norm_num⟩

private instance (n : ℕ) : IsProbabilityMeasure (cubeMeasure n) :=
  have := isProb
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

private theorem restrict_cube (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (centeredCube n) = cubeMeasure n :=
  Measure.restrict_pi_pi _ _

/-- The average of the heat kernel along a linear form over the cube is at most the inverse of
every coefficient. -/
theorem lintegral_heatKernel_le_inv {n : ℕ} {b : ℝ} (hb : 0 < b) (c : Fin n → ℝ) (s : ℝ)
    {i : Fin n} (hi : c i ≠ 0) :
    ∫⁻ x in centeredCube n, ENNReal.ofReal (heatKernel b (∑ j, c j * x j - s)) ≤
      ENNReal.ofReal |c i|⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have := isProb
  rw [restrict_cube]
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ).restrict (Icc (-(1 / 2)) (1 / 2))) i).symm
  unfold cubeMeasure
  rw [← hmp.lintegral_comp (by fun_prop)]
  rw [lintegral_prod_symm' _ (by fun_prop)]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal |c i|⁻¹) fun y ↦ ?_).trans
    (by rw [lintegral_const, measure_univ, mul_one])
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [← lintegral_heatKernel_comp hb hi (∑ j, c (i.succAbove j) * y j - s)]
  refine lintegral_congr fun t ↦ ?_
  have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm (t, y) =
      i.insertNth t y := rfl
  simp [h1, Fin.sum_univ_succAbove _ i, add_sub_assoc]

/-- The Fourier transform of the uniform distribution on `[-1/2, 1/2]`. -/
theorem integral_cexp_eq_sinc (a : ℝ) :
    ∫ t in Icc (-(1 / 2) : ℝ) (1 / 2), Complex.exp ((2 * π * a * t : ℝ) * Complex.I) =
      sinc (π * a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rcases eq_or_ne a 0 with rfl | ha
  · norm_num
  have h0 : 2 * π * a ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left
    (a := -(1 / 2)) (b := 1 / 2) (fun t : ℝ ↦ Complex.exp (t * Complex.I)) h0
  rw [h, show 2 * π * a * -(1 / 2) = -(π * a) by ring, show 2 * π * a * (1 / 2) = π * a by ring,
    integral_exp_mul_I_eq_sinc, Complex.real_smul]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp

private theorem heatKernel_eq {b : ℝ} (hb : 0 < b) (t : ℝ) :
    (heatKernel b t : ℂ) =
      ∫ ξ : ℝ, Complex.exp ((2 * π * ξ * t : ℝ) * Complex.I) * (exp (-π * b * ξ ^ 2) : ℝ) := by
  have h := congrFun (fourier_gaussian_pi (b := (b : ℂ)) (by simpa using hb)) (-t)
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  have hs : ((√b : ℝ) : ℂ) = (b : ℂ) ^ (1 / 2 : ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow hb.le]
    norm_num
  calc (heatKernel b t : ℂ)
      = 1 / (b : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-π / b * ((-t : ℝ)) ^ 2) := by
        rw [← hs, heatKernel]
        push_cast
        ring_nf
    _ = _ := by
        rw [← h]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        simp only [smul_eq_mul]
        push_cast
        ring_nf

/-- **The Fourier bound.** The average of the heat kernel along a linear form over the cube is the
integral of a product of values of `sinc`, damped by a Gaussian. -/
theorem integral_heatKernel_eq {n : ℕ} {b : ℝ} (hb : 0 < b) (c : Fin n → ℝ) (s : ℝ) :
    ((∫ x in centeredCube n, heatKernel b (∑ j, c j * x j - s) : ℝ) : ℂ) =
      ∫ ξ : ℝ, (∏ j, (sinc (π * (c j * ξ)) : ℂ)) *
        (Complex.exp ((-(2 * π * ξ * s) : ℝ) * Complex.I) * (exp (-π * b * ξ ^ 2) : ℝ)) := by
  have hpb : 0 < π * b := by positivity
  rw [restrict_cube, ← integral_complex_ofReal]
  simp_rw [heatKernel_eq hb]
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have h1 (x : Fin n → ℝ) :
        Complex.exp ((2 * π * ξ * (∑ j, c j * x j - s) : ℝ) * Complex.I) *
          (exp (-π * b * ξ ^ 2) : ℝ) =
        (∏ j, Complex.exp ((2 * π * (c j * ξ) * x j : ℝ) * Complex.I)) *
        (Complex.exp ((-(2 * π * ξ * s) : ℝ) * Complex.I) * (exp (-π * b * ξ ^ 2) : ℝ)) := by
      rw [← mul_assoc, ← Complex.exp_sum, ← Complex.exp_add, ← Finset.sum_mul, ← add_mul]
      congr 4
      rw [mul_sub, Finset.mul_sum]
      push_cast
      rw [← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [h1]
    rw [integral_mul_const]
    congr 1
    rw [cubeMeasure, integral_fintype_prod_eq_prod
      (fun j (t : ℝ) ↦ Complex.exp ((2 * π * (c j * ξ) * t : ℝ) * Complex.I))]
    exact Finset.prod_congr rfl fun j _ ↦ integral_cexp_eq_sinc _
  · have h2 : Integrable (fun p : (Fin n → ℝ) × ℝ ↦ exp (-(π * b) * p.2 ^ 2))
        ((cubeMeasure n).prod volume) := (integrable_exp_neg_mul_sq hpb).comp_snd _
    refine h2.mono' (by fun_prop) (.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, norm_of_nonneg (exp_pos _).le, neg_mul, le_refl]

private theorem integral_lt (n : ℕ) (b : ℝ) (c : Fin n → ℝ) (s : ℝ) :
    ENNReal.ofReal (∫ x in centeredCube n, heatKernel b (∑ j, c j * x j - s)) =
      ∫⁻ x in centeredCube n, ENNReal.ofReal (heatKernel b (∑ j, c j * x j - s)) := by
  refine ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun x ↦ heatKernel_nonneg _ _)
  exact ((by fun_prop : Continuous fun x : Fin n → ℝ ↦
    heatKernel b (∑ j, c j * x j - s)).continuousOn).integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The average of the heat kernel along a linear form over the cube is at most the integral of the
product `∏ |sinc (π c_i ξ)|`. -/
theorem lintegral_heatKernel_le_lintegral_prod_sinc {n : ℕ} {b : ℝ} (hb : 0 < b) (c : Fin n → ℝ)
    (s : ℝ) : ∫⁻ x in centeredCube n, ENNReal.ofReal (heatKernel b (∑ j, c j * x j - s)) ≤
      ∫⁻ ξ, ∏ j, ENNReal.ofReal |sinc (π * (c j * ξ))| := by
  rw [← integral_lt,
    ← abs_of_nonneg (integral_nonneg fun x ↦ heatKernel_nonneg b (∑ j, c j * x j - s)),
    ← Real.norm_eq_abs, ← Complex.norm_real, integral_heatKernel_eq hb, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ξ ↦ ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_exp]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (exp_le_one_iff.2 ?_)
  have : 0 ≤ π * b * ξ ^ 2 := by positivity
  linarith

/-- The integral of the square of `t ↦ sinc (π t)` is at most one. -/
theorem lintegral_sinc_sq_le : ∫⁻ t, ENNReal.ofReal (sinc (π * t) ^ 2) ≤ 1 := by
  have h1 (b : ℝ) (hb : 0 < b) :
      ∫⁻ t, ENNReal.ofReal (sinc (π * t) ^ 2 * exp (-π * b * t ^ 2)) ≤ 1 := by
    have hpb : 0 < π * b := by positivity
    have h2 := lintegral_heatKernel_le_inv hb ![1, -1] 0 (i := 0) (by simp)
    have h3 := integral_heatKernel_eq hb ![1, -1] 0
    have h4 (ξ : ℝ) : (∏ j, (sinc (π * ((![1, -1] : Fin 2 → ℝ) j * ξ)) : ℂ)) *
        (Complex.exp ((-(2 * π * ξ * 0) : ℝ) * Complex.I) * (exp (-π * b * ξ ^ 2) : ℝ)) =
        ((sinc (π * ξ) ^ 2 * exp (-π * b * ξ ^ 2) : ℝ) : ℂ) := by
      simp [Fin.prod_univ_two]
      ring
    simp only [h4] at h3
    rw [integral_complex_ofReal, Complex.ofReal_inj] at h3
    rw [← integral_lt, h3] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun t ↦ by positivity)]
    · simpa using h2
    · refine (integrable_exp_neg_mul_sq hpb).mono' (by fun_prop) (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), neg_mul π b]
      refine mul_le_of_le_one_left (exp_pos _).le ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
  have h2 (t : ℝ) : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
      (sinc (π * t) ^ 2 * exp (-π * (1 / ((k : ℝ) + 1)) * t ^ 2))) atTop
      (𝓝 (ENNReal.ofReal (sinc (π * t) ^ 2))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h3 : Continuous fun b : ℝ ↦ sinc (π * t) ^ 2 * exp (-π * b * t ^ 2) := by fun_prop
    simpa [Function.comp_def] using (h3.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  calc ∫⁻ t, ENNReal.ofReal (sinc (π * t) ^ 2)
      = ∫⁻ t, liminf (fun k : ℕ ↦ ENNReal.ofReal
        (sinc (π * t) ^ 2 * exp (-π * (1 / ((k : ℝ) + 1)) * t ^ 2))) atTop :=
        lintegral_congr fun t ↦ (h2 t).liminf_eq.symm
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ t, ENNReal.ofReal
        (sinc (π * t) ^ 2 * exp (-π * (1 / ((k : ℝ) + 1)) * t ^ 2))) atTop :=
        lintegral_liminf_le fun k ↦ by fun_prop
    _ ≤ 1 := liminf_le_of_le (by isBoundedDefault) fun a ha ↦ by
        obtain ⟨k, hk⟩ := ha.exists
        exact hk.trans (h1 _ (by positivity))

end TopComb.CubeSlicing
