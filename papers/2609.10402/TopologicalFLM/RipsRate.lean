module

public import TopologicalFLM.RipsExponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TopComb.SphericalCodes.Rate

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Rips
open TopComb TopComb.Rips

open Real

/-- Strict numerical comparison of the exponents in (51) and (50).
This concerns their coefficients, independently of the code bound. -/
theorem rate_comparison {r : ℝ} (hr : π/2 < r) (hr' : r < π) :
    klRate (sin (π-r)) < -log (sin ((π-r)/2)) := by
  let t := (π-r)/2
  have ht : 0 < t := by dsimp [t];linarith
  have ht' : t < π/4 := by dsimp [t];linarith
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hs' : 0 < sin (π-r) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : √2/2 ≤ cos t := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi ht.le (by linarith) ht'.le
  have hh : exp 1 < 4*cos t := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),sqrt_nonneg 2,exp_one_lt_d9]
  have h : exp 1*sin t < 2*sin (π-r) := by
    rw [show π-r = 2*t by dsimp [t];ring,sin_two_mul]
    nlinarith [mul_lt_mul_of_pos_right hh hs]
  have he := log_lt_log (mul_pos (exp_pos _) hs) h
  rw [log_mul (exp_ne_zero _) hs.ne',log_exp] at he
  have hl : sin (π-r)<1 := by
    rw [←sin_pi_div_two]; apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
  exact (klRate_le hs' hl).trans_lt (by linarith)
end TopologicalFLM.Rips
