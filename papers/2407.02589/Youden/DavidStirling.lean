module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-!
# The prefactor in David's one-above-mean asymptotic

Legendre's duplication formula reduces the analytic prefactor to Stirling's
factorial approximation and the neighboring half-step ratio of Gamma functions.
Log-convexity of the Gamma function gives both bounds for the half-step ratio.
-/

noncomputable section
namespace Youden

open Real Filter Asymptotics
open scoped Topology

/-- The prefactor of the simplex integral for `d + 2` observations. -/
def davidPrefactor (d : ℕ) : ℝ :=
  ((d : ℝ) + 2) * √((d : ℝ) + 2) * Gamma (((d : ℝ) + 1) / 2) /
    (2 * π ^ (((d : ℝ) + 1) / 2) * (d.factorial : ℝ))

/-- David's leading term for the probability that exactly one of `n` observations
exceeds the sample mean. -/
def davidTerm (n : ℕ) : ℝ :=
  √(exp ((n : ℝ) - 2) / (2 * (n : ℝ) ^ (n - 4) * (2 * π) ^ (n - 1)))

private theorem gamma_half_le {x : ℝ} (hx : 0 < x) :
    Gamma (x + 1 / 2) ≤ √x * Gamma x := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (a := 1/2) (b := 1/2)
    hx (show 0 < x + 1 by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1/2*x + 1/2*(x+1) = x+1/2 by ring, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    Gamma_add_one hx.ne', sqrt_mul hx.le] at h
  calc
    _ ≤ _ := h
    _ = _ := by rw [mul_left_comm, mul_self_sqrt (Gamma_pos_of_pos hx).le]

private def gammaHalfRatio (x : ℝ) : ℝ := Gamma (x + 1/2) / (√x * Gamma x)

private theorem gammaHalfRatio_bounds {x : ℝ} (hx : 0 < x) :
    √(x / (x+1/2)) ≤ gammaHalfRatio x ∧ gammaHalfRatio x ≤ 1 := by
  have hy : 0 < x+1/2 := by positivity
  have hd : 0 < √x * Gamma x := mul_pos (sqrt_pos_of_pos hx) (Gamma_pos_of_pos hx)
  constructor
  · rw [sqrt_div hx.le, gammaHalfRatio, div_le_div_iff₀ (sqrt_pos_of_pos hy) hd]
    calc
      √x * (√x * Gamma x) = x * Gamma x := by rw [← mul_assoc, mul_self_sqrt hx.le]
      _ = Gamma (x+1) := (Gamma_add_one hx.ne').symm
      _ ≤ Gamma (x+1/2) * √(x+1/2) := by
        simpa only [show x+1/2+1/2 = x+1 by ring, mul_comm] using gamma_half_le hy
  · exact (div_le_one hd).mpr (gamma_half_le hx)

private theorem tendsto_gammaHalfRatio : Tendsto gammaHalfRatio atTop (𝓝 1) := by
  have hzero := (tendsto_atTop_add_const_right atTop (1/2 : ℝ) tendsto_id).const_div_atTop (1/2)
  have hl : Tendsto (fun x : ℝ => √(x/(x+1/2))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hzero
    have h' : Tendsto (fun x : ℝ => x/(x+1/2)) atTop (𝓝 1) := by
      have hdiff : Tendsto (fun x : ℝ => 1 - (1/2)/(x+1/2)) atTop (𝓝 1) := by simpa using h
      refine hdiff.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp
      linarith
    simpa using h'.sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (gammaHalfRatio_bounds hx).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (gammaHalfRatio_bounds hx).2

private theorem log_gamma_dup {x : ℝ} (hx : 0 < x) :
    log (Gamma x) + log (Gamma (x+1/2)) =
      log (Gamma (2*x)) + (1-2*x)*log 2 + log π / 2 := by
  simpa (disch := positivity) only [log_mul, log_rpow, log_sqrt] using
    congrArg log (Gamma_mul_Gamma_add_half_of_pos hx)

/-- Multiplying by the limiting simplex correction `exp (-1)` leaves two
dimensionless ratios in the squared quotient. -/
private theorem david_ratio_sq (d : ℕ) (hd : 2 ≤ d) :
    (davidPrefactor d * exp (-1) / davidTerm (d+2)) ^ 2 =
      (√π / Stirling.stirlingSeq (d+2)) * gammaHalfRatio (((d:ℝ)+2)/2) := by
  have h₁ := log_gamma_dup (x := ((d:ℝ)+1)/2) (by positivity)
  rw [show ((d:ℝ)+1)/2+1/2 = ((d:ℝ)+2)/2 by ring,
    show 2*(((d:ℝ)+1)/2) = (d:ℝ)+1 by ring, Gamma_nat_eq_factorial] at h₁
  have h₂ := log_gamma_dup (x := ((d:ℝ)+2)/2) (by positivity)
  have hf : Gamma ((d:ℝ)+2) = ((d+1).factorial : ℝ) := by
    convert Gamma_nat_eq_factorial (d+1) using 1
    push_cast
    ring_nf
  rw [show 2*(((d:ℝ)+2)/2) = (d:ℝ)+2 by ring, hf] at h₂
  have hfac : log ((d+2).factorial : ℝ) = log ((d:ℝ)+2) + log ((d+1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    push_cast
    ring_nf
  have h4 : ((d+2-4 : ℕ) : ℝ) = (d:ℝ)-2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1 : ((d+2-1 : ℕ) : ℝ) = (d:ℝ)+1 := by push_cast; ring
  unfold davidPrefactor davidTerm Stirling.stirlingSeq gammaHalfRatio
  apply log_injOn_pos (show 0 < _ by positivity) (show 0 < _ by positivity)
  simp (disch := positivity) only [log_pow, log_div, log_mul, log_sqrt, log_rpow, log_exp, h4, h1,
    Nat.cast_add, Nat.cast_ofNat, hfac]
  linarith only [h₁, h₂]

/-- David's prefactor times the limiting simplex expectation is asymptotic to
the published leading term, with sample size `n = d + 2`. -/
theorem davidPrefactor_isEquivalent :
    (fun d => davidPrefactor d * exp (-1)) ~[atTop] (fun d => davidTerm (d+2)) := by
  have hS := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 2)
  have hSt : Tendsto (fun d => √π / Stirling.stirlingSeq (d+2)) atTop (𝓝 1) := by
    simpa [Pi.div_def, Function.comp_def, (sqrt_pos_of_pos pi_pos).ne'] using
      (tendsto_const_nhds (x := √π)).div hS (sqrt_pos_of_pos pi_pos).ne'
  have hn := tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := tendsto_gammaHalfRatio.comp (hn.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hsq : Tendsto (fun d => (davidPrefactor d * exp (-1) / davidTerm (d+2))^2) atTop (𝓝 1) := by
    have hp : Tendsto (fun d => (√π / Stirling.stirlingSeq (d+2)) * gammaHalfRatio (((d:ℝ)+2)/2))
        atTop (𝓝 1) := by simpa only [Function.comp_apply, mul_one] using hSt.mul hg
    exact hp.congr' ((eventually_ge_atTop 2).mono fun d hd => (david_ratio_sq d hd).symm)
  apply isEquivalent_of_tendsto_one
  have heq (d : ℕ) : 0 ≤ davidPrefactor d * exp (-1) / davidTerm (d+2) := by
    unfold davidPrefactor davidTerm
    positivity
  simpa only [Pi.div_def, sqrt_one, sqrt_sq (heq _)] using hsq.sqrt

/-- Any simplex correction tending to `exp (-1)` gives David's asymptotic. -/
theorem david_isEquivalent_of_correction {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (exp (-1)))) :
    (fun d => davidPrefactor d * c d) ~[atTop] (fun d => davidTerm (d+2)) :=
  ((IsEquivalent.refl (u := davidPrefactor)).mul
    ((isEquivalent_const_iff_tendsto (exp_ne_zero _)).mpr hc)).trans davidPrefactor_isEquivalent

/-- Transfer the simplex factorization with `d + 2` observations to the asymptotic
on the unshifted sample size `n`. -/
theorem david_isEquivalent_of_factorization {p c : ℕ → ℝ}
    (h : ∀ᶠ d in atTop, p (d+2) = davidPrefactor d * c d)
    (hc : Tendsto c atTop (𝓝 (exp (-1)))) : p ~[atTop] davidTerm := by
  have heq : (fun d => p (d+2)) =ᶠ[atTop] (fun d => davidPrefactor d * c d) := h
  have hp := (david_isEquivalent_of_correction hc).congr_left heq.symm
  have hterm (d : ℕ) : davidTerm (d+2) ≠ 0 := by
    unfold davidTerm
    positivity
  have hratio := (isEquivalent_iff_tendsto_one (Eventually.of_forall hterm)).mp hp
  apply isEquivalent_of_tendsto_one
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [Pi.div_apply, Pi.div_def] using hratio

end Youden
