module

public import TopologicalFLM.FixedAngle

@[expose] public section
noncomputable section
namespace TopologicalFLM.Rips
open TopComb TopComb.Rips

open Filter Topology Real Finset
private theorem one : log (1.07736:ℝ) ≤ 0.07452 := by
  have h := log_div_le_sum_range_add (x := (1.07736-1)/(1.07736+1)) (by norm_num) (by norm_num) 2
  norm_num [sum_range_succ] at h ⊢
  linarith
private theorem ratio : log (13.93:ℝ) ≤ 2.6342 := by
  have h := log_div_le_sum_range_add (x := (13.93-8)/(13.93+8)) (by norm_num) (by norm_num) 4
  rw [show (13.93:ℝ) = (13.93/8)*2^3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  norm_num [sum_range_succ] at h ⊢
  linarith [log_two_lt_d9]
private theorem lower : 0.27835 < log (1.321:ℝ) := by
  have h := sum_range_le_log_div (x := (1.321-1)/(1.321+1)) (by norm_num) (by norm_num) 3
  norm_num [sum_range_succ] at h ⊢
  linarith

theorem numeric_rate : klRate (sin (π/3)) < log (1.321:ℝ) := by
  rw [sin_pi_div_three]
  let s := √3/2
  have hs : 0.866024 ≤ s ∧ s ≤ 0.866026 := by
    have e := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have h := Real.sqrt_nonneg 3
    unfold s;constructor <;> nlinarith
  let a := (1+s)/(2*s)
  let b := (1+s)/(1-s)
  have ha : 1 ≤ a ∧ a ≤ 1.07736 := by
    unfold a;constructor
    · rw [le_div_iff₀ (by linarith)];linarith
    rw [div_le_iff₀ (by linarith)];linarith
  have hb : 1 ≤ b ∧ b ≤ 13.93 := by
    unfold b;constructor
    · rw [le_div_iff₀ (by linarith)];linarith
    rw [div_le_iff₀ (by linarith)];linarith
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have he : (1-s)/(1+s) = b⁻¹ := by unfold b;rw [inv_div]
  have h₀ : s ≠ 0 := by linarith
  have h₁ : 1+s ≠ 0 := by linarith
  have h₂ : 1-s ≠ 0 := by linarith
  have ht : 1-b⁻¹ = a⁻¹ := by unfold b a;field_simp;ring
  have e : klRate s = log a + (a-1)*log b := by
    unfold klRate binEntropy
    rw [he,ht,log_inv,log_inv]
    change a*(-b⁻¹*(-log b)-a⁻¹*(-log a)) = _
    rw [show b⁻¹=1-a⁻¹ by linarith]
    field_simp;ring
  change klRate s < _
  rw [e]
  have := (log_le_log pa ha.2).trans one
  have ht' := (log_le_log pb hb.2).trans ratio
  have := mul_le_mul (show a-1 ≤ 0.07736 by linarith) ht' (log_nonneg hb.1) (by norm_num)
  linarith [lower]

theorem two_thirds :
    ∀ᶠ d : ℕ in atTop, index (action (whole d) (r := 2*π/3) (by linarith [pi_pos]) (by linarith [pi_pos])) ≤
      ↑((1.321:ℝ)^d) := by
  have h := fixed_angle (r := 2*π/3) (by linarith [pi_pos]) (by linarith [pi_pos])
    (log 1.321) (by rw [show π-2*π/3=π/3 by ring];exact numeric_rate)
  filter_upwards [h] with d hd
  rwa [mul_comm (log 1.321),exp_nat_mul,exp_log (by norm_num)] at hd
end TopologicalFLM.Rips
