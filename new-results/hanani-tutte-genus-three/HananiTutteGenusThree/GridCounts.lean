import HananiTutteGenusThree.GridRemoved
import Mathlib.SetTheory.Cardinal.Finite

namespace HananiTutteGenusThree.Grid
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

def horizSumEquiv : HEdge ⊕ {p : HAll // Removed p} ≃ HAll where
  toFun p := Sum.elim Subtype.val Subtype.val p
  invFun p := if h:Removed p then .inr ⟨p,h⟩ else .inl ⟨p,h⟩
  left_inv p := by
    rcases p with p|p
    · exact dite_eq_right p.prop
    · exact dite_eq_left p.prop
  right_inv p := by dsimp only; split_ifs <;> rfl

theorem ncard_removed : Nat.card {p : HAll // Removed p}=16 := by
  rw [Nat.card_congr removedEquiv,Nat.card_prod,Nat.card_fin,Nat.card_fin]

theorem ncard_hall : Nat.card HAll=1001000 := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin]

theorem ncard_horizontal : Nat.card HEdge=1000984 := by
  have h := Nat.card_congr horizSumEquiv
  rw [Nat.card_sum,ncard_hall,ncard_removed] at h
  omega

theorem ncard_vertices : Nat.card KVertex=1002004 := by
  simp only [Nat.card_sum,Nat.card_prod,Nat.card_fin]

theorem ncard_edges : Nat.card KEdge=2001996 := by
  simp only [Nat.card_sum,ncard_horizontal,Nat.card_prod,Nat.card_fin]

theorem ncard_darts : Nat.card Dart=4003992 := by
  rw [Nat.card_prod,ncard_edges,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool]

theorem card_vertices : Fintype.card KVertex=1002004 :=
  (Nat.card_eq_fintype_card (α:=KVertex)).symm.trans ncard_vertices

theorem card_edges : Fintype.card KEdge=2001996 :=
  (Nat.card_eq_fintype_card (α:=KEdge)).symm.trans ncard_edges

theorem card_darts : Fintype.card Dart=4003992 :=
  (Nat.card_eq_fintype_card (α:=Dart)).symm.trans ncard_darts

#print axioms card_edges
#print axioms card_vertices
end HananiTutteGenusThree.Grid
