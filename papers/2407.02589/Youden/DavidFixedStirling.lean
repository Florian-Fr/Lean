module

public import Youden.DavidStirling
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-! # The prefactor for a fixed number of observations above the mean -/

noncomputable section
namespace Youden

open Real Filter Asymptotics
open scoped Topology

/-- Gaussian and Gamma factors for the expected number of subsets of `n - k`
observations lying below the mean. -/
def davidFixedPrefactor (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * √((n:ℝ)/k) * (k:ℝ) ^ (((n-k : ℕ):ℝ)/2) * Gamma (((n-k : ℕ):ℝ)/2) /
    (2 * π ^ (((n-k : ℕ):ℝ)/2) * ((n-k-1).factorial : ℝ))

/-- The leading term in equation (4) for a fixed positive `k`. -/
def davidFixedTerm (n k : ℕ) : ℝ :=
  √((k:ℝ) ^ (n-k-1) * exp ((n:ℝ)-2*k) /
    (2 * (k.factorial : ℝ)^2 * (n:ℝ) ^ (n-3*k-1) * (2*π) ^ (n-k)))

/-- Relative to the one-above-mean prefactor with the same number `d + 1` of
selected observations, only a binomial and two elementary powers remain. -/
private theorem fixed_ratio_sq (d k : ℕ) (hk : 0 < k) (hd : 3*k+3 ≤ d) :
    (davidFixedPrefactor (d+1+k) k * exp (-(k:ℝ)) / davidFixedTerm (d+1+k) k)^2 =
      (davidPrefactor d * exp (-1) / davidTerm (d+2))^2 *
      (((d+1+k).choose k : ℝ) / ((((d+1+k:ℕ):ℝ)^k) / (k.factorial:ℝ)))^2 *
      (((d+1+k:ℕ):ℝ) / ((d:ℝ)+2))^(d+1) * exp (1-k) := by
  have hchoose : 0 < (d+1+k).choose k := Nat.choose_pos (by omega)
  have h4 : ((d+2-4 : ℕ):ℝ) = (d:ℝ)-2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1 : ((d+2-1 : ℕ):ℝ) = (d:ℝ)+1 := by push_cast; ring
  have he : ((d+1+k-3*k-1 : ℕ):ℝ) = (d:ℝ) - 2*k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  unfold davidFixedPrefactor davidFixedTerm davidPrefactor davidTerm
  simp only [Nat.add_sub_cancel]
  apply log_injOn_pos (show 0 < _ by positivity) (show 0 < _ by positivity)
  simp (disch := positivity) only [log_pow, log_mul, log_div, log_rpow, log_sqrt, log_exp, h4, h1,
    he, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem tendsto_shifted_power (k : ℕ) :
    Tendsto (fun d : ℕ => (((d+1+k:ℕ):ℝ) / ((d:ℝ)+2))^(d+1)) atTop (𝓝 (exp ((k:ℝ)-1))) := by
  have hk := (tendsto_one_add_div_pow_exp (k:ℝ)).comp (tendsto_add_atTop_nat 1)
  have h1 := (tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)
  rw [exp_sub]
  refine (hk.div h1 (exp_ne_zero _)).congr (fun d => ?_)
  simp only [Pi.div_apply, Function.comp_apply, ← div_pow, Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp
  ring

/-- For every fixed positive `k`, the Gaussian prefactor times the limiting
Dirichlet correction gives the leading term in David's equation (4). -/
theorem davidFixedPrefactor_isEquivalent {k : ℕ} (hk : 0 < k) :
    (fun n => davidFixedPrefactor n k * exp (-(k:ℝ))) ~[atTop] (fun n => davidFixedTerm n k) := by
  have h₁ := (isEquivalent_iff_tendsto_one (v := fun d => davidTerm (d+2))
    (Eventually.of_forall fun d => by unfold davidTerm; positivity)).mp davidPrefactor_isEquivalent
  have hC := (isEquivalent_iff_tendsto_one (v := fun n : ℕ => (n:ℝ)^k / (k.factorial:ℝ))
    ((eventually_gt_atTop 0).mono fun n hn => by positivity)).mp (isEquivalent_choose k)
  have hC' := hC.comp ((tendsto_add_atTop_nat k).comp (tendsto_add_atTop_nat 1))
  have hP := (((h₁.pow 2).mul (hC'.pow 2)).mul (tendsto_shifted_power k)).mul_const (exp (1-k))
  have hsq : Tendsto (fun d : ℕ =>
      (davidFixedPrefactor (d+1+k) k * exp (-(k:ℝ)) / davidFixedTerm (d+1+k) k)^2)
      atTop (𝓝 1) := by
    have hc : exp ((k:ℝ)-1) * exp (1-k) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
    rw [one_pow, one_mul, one_mul, hc] at hP
    simp only [Pi.div_apply, Function.comp_apply] at hP
    exact hP.congr' ((eventually_ge_atTop (3*k+3)).mono fun d hd => (fixed_ratio_sq d k hk hd).symm)
  have hpos (d : ℕ) : 0 ≤ davidFixedPrefactor (d+1+k) k * exp (-(k:ℝ)) / davidFixedTerm (d+1+k) k := by
    unfold davidFixedPrefactor davidFixedTerm
    simp only [Nat.add_sub_cancel]
    positivity
  apply isEquivalent_of_tendsto_one
  apply (tendsto_add_atTop_iff_nat k).mp
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Pi.div_def, sqrt_one, sqrt_sq (hpos _)] using hsq.sqrt

/-- The ratio between consecutive leading terms contains the decaying geometric
factor `((k-1)/k)^(n-k)` even after multiplying the numerator by `n`. -/
theorem davidFixedTerm_pred_ratio_sq {n k : ℕ} (hk : 1 < k) (hn : 3*k+1 ≤ n) :
    ((n:ℝ) * davidFixedTerm n (k-1) / davidFixedTerm n k)^2 =
      (((k.factorial:ℝ) / ((k-1).factorial:ℝ))^2 * exp 2 / (2*π)) *
        ((k:ℝ)/n) * ((((k-1 : ℕ):ℝ)/(k:ℝ))^(n-k)) := by
  have hk' : 0 < k-1 := by omega
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  unfold davidFixedTerm
  apply log_injOn_pos (show 0 < _ by positivity) (show 0 < _ by positivity)
  simp (disch := positivity) only [log_pow, log_div, log_mul, log_sqrt, log_exp]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem davidFixedTerm_pred_isLittleO {k : ℕ} (hk : 1 < k) :
    (fun n : ℕ => (n:ℝ) * davidFixedTerm n (k-1)) =o[atTop] (fun n => davidFixedTerm n k) := by
  have hk' : 0 < k-1 := by omega
  have hk0 : 0 < k := by omega
  have hq : (((k-1:ℕ):ℝ)/(k:ℝ)) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    exact_mod_cast (show k-1 < k by omega)
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ ((k-1:ℕ):ℝ)/(k:ℝ) by positivity)
    hq).comp (tendsto_sub_atTop_nat k)
  have hdiv := tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
  have hratio : Tendsto (fun n : ℕ => ((n:ℝ)*davidFixedTerm n (k-1)/davidFixedTerm n k)^2)
      atTop (𝓝 0) := by
    have h := (hdiv.const_mul (((k.factorial:ℝ)/((k-1).factorial:ℝ))^2 * exp 2 / (2*π))).mul hpow
    simp only [Function.comp_apply, mul_zero] at h
    exact h.congr' ((eventually_ge_atTop (3*k+1)).mono fun _ hn =>
      (davidFixedTerm_pred_ratio_sq hk hn).symm)
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : 0 < davidFixedTerm n k := by unfold davidFixedTerm; positivity
    exact fun hz => (h.ne' hz).elim
  · have hp (n : ℕ) : 0 ≤ (n:ℝ)*davidFixedTerm n (k-1) / davidFixedTerm n k := by
      unfold davidFixedTerm
      positivity
    simpa only [sqrt_sq (hp _), sqrt_zero] using hratio.sqrt

private theorem fixedPrefactor_isTheta {k : ℕ} (hk : 0 < k) :
    (fun n => davidFixedPrefactor n k) =Θ[atTop] (fun n => davidFixedTerm n k) := by
  apply (isTheta_const_mul_left (exp_ne_zero (-(k:ℝ)))).mp
  simpa only [mul_comm] using (davidFixedPrefactor_isEquivalent hk).isTheta

/-- After counting the possible extra observations, the preceding term still
has smaller asymptotic order than the prefactor for `k`. -/
theorem davidFixedPrefactor_pred_isLittleO {k : ℕ} (hk : 1 < k) :
    (fun n : ℕ => (n:ℝ)*davidFixedPrefactor n (k-1)) =o[atTop] (fun n => davidFixedPrefactor n k) :=
  (((isTheta_refl (fun n : ℕ => (n:ℝ)) atTop).mul
    (fixedPrefactor_isTheta (show 0 < k-1 by omega))).trans_isLittleO
    (davidFixedTerm_pred_isLittleO hk)).trans_isTheta (fixedPrefactor_isTheta (k := k) (by omega)).symm

/-- Multiply the fixed-`k` prefactor by the limiting simplex expectation. -/
theorem davidFixed_isEquivalent_of_correction {k : ℕ} (hk : 0 < k) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (exp (-(k:ℝ))))) :
    (fun n => davidFixedPrefactor n k * c n) ~[atTop] (fun n => davidFixedTerm n k) :=
  ((IsEquivalent.refl (u := fun n => davidFixedPrefactor n k)).mul
    ((isEquivalent_const_iff_tendsto (exp_ne_zero _)).mpr hc)).trans (davidFixedPrefactor_isEquivalent hk)

end Youden
