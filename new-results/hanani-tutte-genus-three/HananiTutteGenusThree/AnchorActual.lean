import HananiTutteGenusThree.AnchorCycles
import HananiTutteGenusThree.RibbonState

namespace HananiTutteGenusThree.Anchor
open HananiTutteGenusThree.Ribbon
open HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Certificate
open Equiv Equiv.Perm

/-- Any actual anchored rotation system, with the three free rotations indexed
among the six cyclic orders, has Euler characteristic at most -6. Hence its
capped orientable ribbon surface has genus at least four. -/
theorem anchor_actual_euler_bound {F : Type} [DecidableEq F] [Fintype F]
    (R : RibbonData AnchorDart (Fin 7) (Fin 16) F)
    (a b c : Fin 6)
    (hp : ∀ d, ((R.next*R.rev) d).val=faceNext (anchorRot a.val b.val c.val) d.val) :
    R.surface.eulerChar≤-6 := by
  have hf := ribbon_face_cycles R
  have hc := anchor_cycle_bound (R.next*R.rev) a b c hp
  rw [hf] at hc
  have he := R.eulerChar_ribbon
  simp only [Fintype.card_fin,Nat.cast_ofNat] at he
  omega

theorem anchor_actual_genus_bound {F : Type} [DecidableEq F] [Fintype F]
    (R : RibbonData AnchorDart (Fin 7) (Fin 16) F)
    (a b c : Fin 6)
    (hp : ∀ d, ((R.next*R.rev) d).val=faceNext (anchorRot a.val b.val c.val) d.val)
    (g : Nat) (hχ:R.surface.eulerChar=2-2*(g:Int)) : 4≤g := by
  have h := anchor_actual_euler_bound R a b c hp
  omega

#print axioms anchor_actual_genus_bound
end HananiTutteGenusThree.Anchor
