import HananiTutteGenusThree.DeletionSchedule
import HananiTutteGenusThree.RibbonState
import HananiTutteGenusThree.GridFaceCount

set_option linter.unusedSimpArgs false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
open HananiTutteGenusThree.Ribbon
variable {D L : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

theorem sameCycle_iff_label (p : Perm D) (l : D→L)
    (C : ∀ f : L, CycleCoordinates p l f) (hinv:∀ d,l (p d)=l d)
    (a b : D) : p.SameCycle a b ↔ l a=l b := by
  constructor
  · exact invariant_cycle p l hinv
  · intro hab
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

end HananiTutteGenusThree.RotationMinor

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon
open HananiTutteGenusThree.RotationMinor
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
variable {F : Type} [DecidableEq F] [Fintype F]

def dartPair (e : KEdge) : Dart×Dart := ((e,false),(e,true))

theorem dartPair_injective : Function.Injective dartPair := by
  intro e f h
  exact congrArg (fun x : Dart×Dart=>x.1.1) h

def deletionList (U : Set KEdge) : List (Dart×Dart) := by
  classical
  exact ((Finset.univ.filter (fun e:KEdge=>e∉U)).toList).map dartPair

theorem deletionList_mem (U : Set KEdge) (p : Dart×Dart) :
    p∈deletionList U ↔ ∃ e:KEdge,e∉U ∧ dartPair e=p := by
  classical
  simp [deletionList,and_left_comm]

theorem deletionList_protected (U : Set KEdge) (d : Dart) :
    Protected (deletionList U) d ↔ d.1∈U := by
  constructor
  · intro h
    by_contra hn
    have hm := (deletionList_mem U (dartPair d.1)).2 ⟨d.1,hn,rfl⟩
    have hf := h _ hm
    rcases d with ⟨e,s⟩
    cases s
    · exact hf.1 rfl
    · exact hf.2 rfl
  · intro h f hf
    obtain ⟨e,he,rfl⟩ := (deletionList_mem U f).1 hf
    refine ⟨?_,?_⟩ <;> intro hh
    all_goals
      have hh' : d.1=e := congrArg Prod.fst hh
      exact he (hh' ▸ h)

theorem deletionList_disjoint (U : Set KEdge) : (deletionList U).Pairwise DisjointPairs := by
  classical
  have hn : (deletionList U).Nodup := by
    unfold deletionList
    exact ((Finset.nodup_toList _).map dartPair_injective)
  apply List.Pairwise.imp_of_mem (R:=fun a b => a≠b) _ hn
  intro p q hp hq hne
  obtain ⟨e,_,rfl⟩ := (deletionList_mem U p).1 hp
  obtain ⟨f,_,rfl⟩ := (deletionList_mem U q).1 hq
  have hef : e≠f := fun h=>hne (congrArg dartPair h)
  unfold DisjointPairs Away dartPair
  simp only [Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,and_false,not_false_eq_true,
     and_true,not_and_or,ne_eq]
  tauto

theorem deletionList_count (U : Set KEdge) : (deletionList U).length≤Fintype.card KEdge := by
  classical
  unfold deletionList
  rw [List.length_map,Finset.length_toList]
  exact Finset.card_le_univ _

theorem grid_sameCycle_vertex (R : GridRotation F) (d e : Dart) :
    R.ribbon.next.SameCycle d e ↔ tail d=tail e := by
  have h := sameCycle_iff_label R.ribbon.next R.ribbon.vertex R.ribbon.vertex_cycle R.ribbon.vertex_next d e
  simpa only [R.vertex_eq] using h

def gridState (R : GridRotation F) : RotationState Dart := ⟨R.ribbon.next,R.ribbon.rev,2001996,0⟩

theorem gridState_eq (R : GridRotation F) :
    gridState R=RotationMinor.RibbonData.asState R.ribbon := by
  unfold gridState RotationMinor.RibbonData.asState
  rw [card_edges]

/-- Every spanning edge subset of the exact K graph (no isolated vertices)
can be extracted by an actual nonloop rotation-minor deletion sequence. -/
theorem grid_deletion_schedule (R : GridRotation F) (U : Set KEdge)
    (hspan : ∀ v:KVertex, ∃ d:Dart, tail d=v ∧ d.1∈U) :
    DeletionSchedule (gridState R) (deletionList U) := by
  classical
  have hcount := deletionList_count U
  rw [card_edges] at hcount
  refine ⟨deletionList_disjoint U,hcount,?_,?_,?_⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := (deletionList_mem U p).1 hp
    refine ⟨?_,?_,?_⟩
    · intro hh
      have hb := congrArg Prod.snd hh
      change false=true at hb
      contradiction
    · change R.ribbon.rev (e,false)=(e,true)
      rw [R.rev_eq]
      rfl
    · change R.ribbon.rev (e,true)=(e,false)
      rw [R.rev_eq]
      rfl
  · intro p hp
    obtain ⟨e,_,rfl⟩ := (deletionList_mem U p).1 hp
    intro h
    have he := (grid_sameCycle_vertex R (e,false) (e,true)).1 h
    exact tail_ne_head (e,false) he
  · intro p hp
    obtain ⟨e,_,rfl⟩ := (deletionList_mem U p).1 hp
    obtain ⟨a,ha,hau⟩ := hspan (tail (e,false))
    obtain ⟨b,hb,hbu⟩ := hspan (tail (e,true))
    exact ⟨a,b,(deletionList_protected U a).2 hau,(deletionList_protected U b).2 hbu,
      (grid_sameCycle_vertex R _ _).2 ha.symm,(grid_sameCycle_vertex R _ _).2 hb.symm⟩

theorem spanning_subgraph_rotation_cost (R : GridRotation F) (U : Set KEdge)
    (hspan : ∀ v:KVertex, ∃ d:Dart, tail d=v ∧ d.1∈U) :
    (deleteMany (RotationMinor.RibbonData.asState R.ribbon) (deletionList U)).cost≤
    (RotationMinor.RibbonData.asState R.ribbon).cost :=
  by rw [←gridState_eq]; exact deletion_schedule_cost _ _ (grid_deletion_schedule R U hspan)

#print axioms spanning_subgraph_rotation_cost
end
end HananiTutteGenusThree.Grid
