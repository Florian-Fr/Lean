import HananiTutteGenusThree.RotationLeaf
import HananiTutteGenusThree.RibbonRealization
import HananiTutteGenusThree.GridFaceCount

set_option linter.unusedSimpArgs false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
open HananiTutteGenusThree.Ribbon
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

structure RotationState (D : Type) where
  σ : Perm D
  α : Perm D
  e : Nat
  r : Nat

noncomputable def RotationState.cost (P : RotationState D) : Int :=
  genusCost P.σ P.α P.e P.r

def RotationState.delete (P : RotationState D) (a b : D) : RotationState D :=
  ⟨deleteVert P.σ a b,removeRev P.α a b,P.e-1,P.r+2⟩

def RotationState.contract (P : RotationState D) (a b : D) : RotationState D :=
  ⟨contractVert P.σ a b,removeRev P.α a b,P.e-1,P.r+2⟩

/-- Elementary nonloop rotation-minor steps, with isolated deleted darts retained
as fixed points. The hypotheses exclude deleting the sole edge of a component. -/
inductive MinorStep : RotationState D→RotationState D→Prop
  | delete (P : RotationState D) (a b : D)
      (he:0<P.e) (hab:a≠b) (hdiff:¬P.σ.SameCycle a b)
      (ha:P.α a=b) (hb:P.α b=a) (hsa:P.σ a≠a) (hsb:P.σ b≠b) :
      MinorStep P (P.delete a b)
  | leaf (P : RotationState D) (a b : D)
      (he:0<P.e) (hab:a≠b) (hdiff:¬P.σ.SameCycle a b)
      (ha:P.α a=b) (hb:P.α b=a) (hsa:P.σ a=a) (hsb:P.σ b≠b) :
      MinorStep P (P.delete a b)
  | contract (P : RotationState D) (a b : D)
      (he:0<P.e) (hab:a≠b) (hdiff:¬P.σ.SameCycle a b)
      (ha:P.α a=b) (hb:P.α b=a) (hn:¬(P.σ a=a ∧ P.σ b=b)) :
      MinorStep P (P.contract a b)

theorem minorStep_cost {P Q : RotationState D} (h:MinorStep P Q) : Q.cost≤P.cost := by
  cases h with
  | delete a b he hab hdiff ha hb hsa hsb =>
    exact delete_cost_nonincrease P.σ P.α a b P.e P.r he hab hdiff ha hb hsa hsb
  | leaf a b he hab hdiff ha hb hsa hsb =>
    exact le_of_eq (delete_leaf_cost_eq P.σ P.α a b P.e P.r he hab hdiff ha hb hsa hsb)
  | contract a b he hab hdiff ha hb hn =>
    exact le_of_eq (contract_cost_eq P.σ P.α a b P.e P.r he hab hdiff ha hb hn)

theorem minor_sequence_cost {P Q : RotationState D}
    (h:Relation.ReflTransGen MinorStep P Q) : Q.cost≤P.cost := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (minorStep_cost hstep).trans ih

/-- Labeled cyclic coordinates identify permutation cycle space with the set
of labels, irrespective of the number of darts. -/
theorem cycleCard_of_coordinates {L : Type} (p : Perm D) (l : D→L)
    (C : ∀ f : L, CycleCoordinates p l f) (hinv:∀ d,l (p d)=l d) :
    cycleCard p=Nat.card L := by
  let f : Cycles p→L := descend p l hinv
  have hs : Function.Surjective f := by
    intro z
    refine ⟨label p ((C z).pos 0),?_⟩
    exact ((C z).cover _).2 ⟨0,rfl⟩
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    change l a=l b at hab
    apply (label_eq_iff p a b).2
    let T := C (l a)
    obtain ⟨i,hi⟩ := (T.cover a).1 rfl
    obtain ⟨j,hj⟩ := (T.cover b).1 hab.symm
    have hcycle (k : Nat) : (p ^ k) (T.pos 0)=T.pos (Fin.ofNat _ k) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ',mul_apply,ih,T.succ]
        congr 1
        apply Fin.ext
        simp [Fin.val_add,Fin.val_ofNat,Fin.val_one,Nat.mod_add_mod]
    have hcycle' (i : Fin (T.n+2)) : p.SameCycle (T.pos 0) (T.pos i) := by
      refine ⟨(i.val:Int),?_⟩
      rw [zpow_natCast]
      have h := hcycle i.val
      have he : Fin.ofNat (T.n+2) i.val=i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      rw [he] at h
      exact h
    rw [←hi,←hj]
    exact (hcycle' i).symm.trans (hcycle' j)
  exact Nat.card_eq_of_bijective f ⟨hi,hs⟩

end HananiTutteGenusThree.RotationMinor
