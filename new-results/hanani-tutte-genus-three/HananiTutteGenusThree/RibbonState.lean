import HananiTutteGenusThree.RotationSequence

set_option linter.unusedSectionVars false

namespace HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Ribbon
open Equiv Equiv.Perm
variable {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype D] [Fintype V] [Fintype E] [Fintype F]

def RibbonData.asState (R : RibbonData D V E F) : RotationState D :=
  ⟨R.next,R.rev,Fintype.card E,0⟩

theorem ribbon_vertex_cycles (R : RibbonData D V E F) :
    cycleCard R.next=Fintype.card V := by
  rw [cycleCard_of_coordinates R.next R.vertex R.vertex_cycle R.vertex_next,Nat.card_eq_fintype_card]

theorem ribbon_face_cycles (R : RibbonData D V E F) :
    cycleCard (R.next*R.rev)=Fintype.card F := by
  have h := cycleCard_of_coordinates (R.rev.trans R.next) R.face R.face_cycle R.face_next_rev
  exact h.trans Nat.card_eq_fintype_card

theorem ribbon_state_cost (R : RibbonData D V E F) (hd:Fintype.card D=2*Fintype.card E) :
    (RibbonData.asState R).cost=2-R.surface.eulerChar := by
  have hv := ribbon_vertex_cycles R
  have hf := ribbon_face_cycles R
  have hχ := R.eulerChar_ribbon
  unfold RotationState.cost RibbonData.asState genusCost
  dsimp only
  rw [hv,hf]
  omega

#print axioms ribbon_state_cost
end HananiTutteGenusThree.RotationMinor
