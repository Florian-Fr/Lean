import HananiTutteGenusThree.CombCycles
import HananiTutteGenusThree.RibbonState

namespace HananiTutteGenusThree.Comb
open HananiTutteGenusThree.Ribbon
open HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Certificate
open Equiv Equiv.Perm

theorem comb_actual_euler_bound {F : Type} [DecidableEq F] [Fintype F]
    (R : RibbonData CombDart (Fin 19) (Fin 28) F)
    (a b c : Fin 6)
    (hp : ∀ d, ((R.next*R.rev) d).val=faceNext (combRot a.val b.val c.val) d.val) :
    R.surface.eulerChar≤-6 := by
  have hf := ribbon_face_cycles R
  have hc := comb_cycle_bound (R.next*R.rev) a b c hp
  rw [hf] at hc
  have he := R.eulerChar_ribbon
  simp only [Fintype.card_fin,Nat.cast_ofNat] at he
  omega

theorem comb_actual_genus_bound {F : Type} [DecidableEq F] [Fintype F]
    (R : RibbonData CombDart (Fin 19) (Fin 28) F)
    (a b c : Fin 6)
    (hp : ∀ d, ((R.next*R.rev) d).val=faceNext (combRot a.val b.val c.val) d.val)
    (g : Nat) (hχ:R.surface.eulerChar=2-2*(g:Int)) : 4≤g := by
  have h := comb_actual_euler_bound R a b c hp
  omega

/-- No actual rotation with the prescribed comb skeleton can have genus cost
less than eight. This uses the genuine Mathlib face-cycle quotient. -/
theorem comb_cost_bound (Q : RotationState CombDart) (a b c : Fin 6) (he:Q.e=28)
    (hr:Q.r=0) (hv:cycleCard Q.σ=19)
    (hp : ∀ d, ((Q.σ*Q.α) d).val=faceNext (combRot a.val b.val c.val) d.val) :
    8≤Q.cost := by
  have hf := comb_cycle_bound (Q.σ*Q.α) a b c hp
  unfold RotationState.cost genusCost
  omega

#print axioms comb_actual_genus_bound
#print axioms comb_cost_bound
end HananiTutteGenusThree.Comb
