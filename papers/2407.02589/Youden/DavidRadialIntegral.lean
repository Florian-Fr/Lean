module

public import Youden.DavidFixedStirling
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! # The Gamma radial integral and the Gaussian normalization -/

noncomputable section
namespace Youden

open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Weighting a unit-rate gamma law by `exp (r - c r²)` cancels its exponential
density and leaves a Gaussian moment on the positive half-line. -/
theorem radial_gammaIntegral (d : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫⁻ r : ℝ, ENNReal.ofReal (exp (r-c*r^2)) ∂gammaMeasure ((d:ℝ)+1) 1) =
      ENNReal.ofReal ((d.factorial:ℝ)⁻¹ * (1/2) * Gamma (((d:ℝ)+1)/2) * c ^ (-((d:ℝ)+1)/2)) := by
  let F := fun r : ℝ => (d.factorial:ℝ)⁻¹ * (r^(d:ℝ) * exp (-c*r^2))
  have hi : IntegrableOn F (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hc (show (-1:ℝ) < d by linarith [Nat.cast_nonneg (α := ℝ) d])).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] F :=
    (ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun r (hr : 0 < r) => by
      dsimp [F]
      positivity
  have hpdf : Measurable (gammaPDF ((d:ℝ)+1) 1) := (measurable_gammaPDFReal ((d:ℝ)+1) 1).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hpdf (by fun_prop)]
  rw [← lintegral_add_compl _ measurableSet_Ici, compl_Ici]
  have hneg : (∫⁻ r in Iio (0:ℝ), (gammaPDF ((d:ℝ)+1) 1 *
      (fun r => ENNReal.ofReal (exp (r-c*r^2)))) r) = 0 := by
    apply setLIntegral_eq_zero measurableSet_Iio
    intro r (hr : r < 0)
    simp [gammaPDF_of_neg hr]
  rw [hneg, add_zero, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := 0))]
  calc
    _ = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (F r) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r (hr : 0 < r)
      simp only [Pi.mul_apply, gammaPDF_of_nonneg hr.le, one_rpow, Gamma_nat_eq_factorial,
        add_sub_cancel_right, one_mul, one_div]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [F]
      rw [mul_assoc, ← exp_add]
      ring_nf
    _ = ENNReal.ofReal (∫ r in Ioi (0:ℝ), F r) := (ofReal_integral_eq_lintegral_ofReal hi hnn).symm
    _ = _ := by
      dsimp [F]
      rw [integral_const_mul]
      have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (d:ℝ)) two_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) hc
      simp only [rpow_two] at h
      rw [h]
      ring_nf

/-- Collect the radial and Gaussian factors for a single point above the mean. -/
theorem davidPrefactor_eq_product (d : ℕ) :
    davidPrefactor d =
      (((d:ℝ)+2)^2 * (√(2*π))⁻¹ ^ (d+2) * √(π / (((d:ℝ)+2)/2))) *
      ((d.factorial:ℝ)⁻¹ * (1/2) * Gamma (((d:ℝ)+1)/2) * (2:ℝ) ^ (((d:ℝ)+1)/2)) := by
  unfold davidPrefactor
  apply log_injOn_pos (show 0 < _ by positivity) (show 0 < _ by positivity)
  simp (disch := positivity) only [log_pow, log_div, log_mul, log_sqrt, log_rpow, log_inv,
    log_one, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Collect the radial and Gaussian factors for all subsets of the specified size. -/
theorem davidFixedPrefactor_eq_product (d : ℕ) {k : ℕ} (hk : 0 < k) :
    davidFixedPrefactor (d+1+k) k =
      ((d+1+k).choose k : ℝ) *
      (((d+1+k:ℕ):ℝ) * (√(2*π))⁻¹ ^ (d+1) * (√(2*π*k))⁻¹ *
        √(π / (((d+1+k:ℕ):ℝ)/2))) *
      ((d.factorial:ℝ)⁻¹ * (1/2) * Gamma (((d:ℝ)+1)/2) * (2*k:ℝ) ^ (((d:ℝ)+1)/2)) := by
  have hchoose : 0 < (d+1+k).choose k := Nat.choose_pos (by omega)
  unfold davidFixedPrefactor
  simp only [Nat.add_sub_cancel]
  apply log_injOn_pos (show 0 < _ by positivity) (show 0 < _ by positivity)
  simp (disch := positivity) only [log_pow, log_div, log_mul, log_sqrt, log_rpow, log_inv,
    log_one, Nat.cast_add, Nat.cast_one]
  ring

end Youden
