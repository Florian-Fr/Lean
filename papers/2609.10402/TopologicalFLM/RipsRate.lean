module

public import TopologicalFLM.RipsExponential
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Rips

open Real
def binEntropy (p : ℝ) := -p * log p - (1-p)*log (1-p)
def klRate (s : ℝ) := ((1+s)/(2*s))*binEntropy ((1-s)/(1+s))
private def diffLog (s : ℝ) := (1+s)*log (1+s)-(1-s)*log (1-s)-2*s
private theorem deriv_diffLog (x : ℝ) (h₁ : 0 < 1+x) (h₂ : 0 < 1-x) :
    HasDerivAt diffLog (log ((1+x)*(1-x))) x := by
  have h := (hasDerivAt_const x 1).add (hasDerivAt_id x)
  have h' := (hasDerivAt_const x 1).sub (hasDerivAt_id x)
  have ht := ((h.mul (h.log h₁.ne')).sub (h'.mul (h'.log h₂.ne'))).sub ((hasDerivAt_id x).const_mul 2)
  rw [log_mul h₁.ne' h₂.ne']
  convert ht using 1 <;> first | rfl | (dsimp;field_simp;ring)

theorem klRate_le {s : ℝ} (hp : 0 < s) (hl : s < 1) : klRate s ≤ 1-log (2*s) := by
  have ha (x) (hx : x ∈ Set.Icc 0 s) := deriv_diffLog x (by linarith [hx.1]) (by linarith [hx.2])
  have hr : AntitoneOn diffLog (Set.Icc 0 s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => (ha x hx).continuousAt.continuousWithinAt)
      (fun x hx => (ha x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    obtain ⟨h,h'⟩ := interior_subset hx
    rw [(ha x ⟨h,h'⟩).deriv]
    exact log_nonpos (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have e : diffLog s ≤ 0 := by simpa [diffLog] using hr ⟨le_rfl,hp.le⟩ ⟨hp.le,le_rfl⟩ hp.le
  have he : klRate s = 1-log (2*s) + diffLog s/(2*s) := by
    unfold klRate binEntropy diffLog
    rw [show 1-(1-s)/(1+s) = 2*s/(1+s) by field_simp;ring,
      log_div (by linarith) (by positivity),log_div (by positivity) (by positivity)]
    field_simp;ring
  rw [he]; linarith [div_nonpos_of_nonpos_of_nonneg e (show 0 ≤ 2*s by positivity)]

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
