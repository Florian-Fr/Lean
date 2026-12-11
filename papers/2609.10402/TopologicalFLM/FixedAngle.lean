module

public import TopologicalFLM.RipsRate
public import TopComb.SphericalCodes.KabatianskyLevenshtein
public import TopologicalFLM.RipsPolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TopComb.SphericalCodes.FixedAngle
public import TopologicalFLM.Rips

@[expose] public section
noncomputable section
namespace TopologicalFLM.Rips
open TopComb TopComb.Rips

open Filter Topology Real Finset
open scoped Classical

/-- Equation (51), in the equivalent eventual upper rate formulation. We
fix a mesh for each slack in the rate before sending dimension to infinity. -/
theorem fixed_angle {r : ℝ} (h : π/2 < r) (hr : r < π) :
    Rate r hr (by linarith [pi_pos]) (klRate (sin (π-r))) := by
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  obtain ⟨s,hs,hst,ht⟩ := smaller (sub_pos.mpr hr) (by linarith) hc
  let ε := (π-r-s)/2
  have he : 0 < ε := by unfold ε;linarith
  have heq : π-r-2*ε=s := by unfold ε;ring
  filter_upwards [code_transfer hs (by linarith) ht,log_subexp he (sub_pos.mpr hc')] with d hd hl
  have hv := whole_sphere d hr (by linarith [pi_pos]) he (by linarith)
  rw [show packing d (π-r-2*ε)=packing d s from congrArg (packing d) heq] at hv
  refine hv.trans (WithTop.coe_le_coe.mpr ?_)
  calc
    _ = (packing d s:ℝ)*(4*log (2*(covering d ε:ℝ))^2) := by ring
    _ ≤ exp (c*d)*exp ((b-c)*d) := mul_le_mul (hd s le_rfl) hl (by positivity) (by positivity)
    _ = _ := by rw [←exp_add];congr 1;ring

/-- An exponential separation from the direct covering number itself. -/
theorem exponential_gap {r : ℝ} (h : π/2 < r) (hr : r < π) :
    ∃ δ : ℝ,0 < δ ∧ ∀ᶠ d : ℕ in atTop,index (action (whole d) hr (by linarith [pi_pos])) ≤
      ↑(exp (-δ*d)*(covering d ((π-r)/2):ℝ)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (rate_comparison h hr)
  let t := (π-r)/2
  have ht : 0 < t := by unfold t;linarith
  have ht' : t < π/2 := by unfold t;linarith [pi_pos]
  have hp := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  refine ⟨-log (sin t)-b,sub_pos.mpr hb',?_⟩
  filter_upwards [fixed_angle h hr b hb] with d hd
  refine hd.trans (WithTop.coe_le_coe.mpr ?_)
  have hc := covering_sine d ht ht'.le
  calc
    _ = exp (-(-log (sin t)-b)*d)*(sin t)⁻¹^d := by
      rw [show b*(d:ℝ) = -(-log (sin t)-b)*d+(d:ℝ)*(-log (sin t)) by ring,exp_add,exp_nat_mul,exp_neg,exp_log hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
end TopologicalFLM.Rips
