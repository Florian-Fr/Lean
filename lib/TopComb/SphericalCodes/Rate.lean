module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

/-!
# Rates of spherical codes

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/RipsRate.lean`
(general part).
-/

noncomputable section
open Finset
namespace TopComb.Rips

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

end TopComb.Rips
