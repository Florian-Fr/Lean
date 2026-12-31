import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The algebraic puncture move for actual presented groups. Replacing an
old sheet relation r=1 by a new boundary generator b with relation b*r=1
eliminates exactly the old relation. If the old sheet relation is redundant,
this move is an isomorphism preserving all other generators.

The identification of a geometric punctured sheet with this presentation
is a separate topological step. -/
namespace RandomThresholds.Pruning

variable {α : Type*} (R : Set (FreeGroup α)) (r : FreeGroup α)

/-- Include the original free generators in the punctured alphabet. -/
def punctureIncl : FreeGroup α →* FreeGroup (Option α) := FreeGroup.map some

/-- The punctured sheet presentation: every old relation other than
the one removed is retained, and the new boundary generator is defined
by the old sheet word. -/
def punctureRels : Set (FreeGroup (Option α)) :=
  punctureIncl '' R ∪ {FreeGroup.of none * punctureIncl r}

def punctureAssign : Option α → PresentedGroup R
  | none => (PresentedGroup.mk R r)⁻¹
  | some a => PresentedGroup.of a

theorem punctureAssign_lift_incl :
    (FreeGroup.lift (punctureAssign R r)).comp (punctureIncl (α := α)) =
      PresentedGroup.mk R := by
  apply FreeGroup.ext_hom
  intro a
  simp [punctureAssign,punctureIncl,PresentedGroup.of]

theorem punctureAssign_lift_rel (w : FreeGroup (Option α)) (hw : w ∈ punctureRels R r) :
    FreeGroup.lift (punctureAssign R r) w = 1 := by
  rcases hw with ⟨q,hq,rfl⟩|hw
  · have h := DFunLike.congr_fun (punctureAssign_lift_incl R r) q
    exact h.trans (PresentedGroup.one_of_mem hq)
  · rw [Set.mem_singleton_iff] at hw
    subst w
    rw [map_mul,FreeGroup.lift_apply_of]
    have h := DFunLike.congr_fun (punctureAssign_lift_incl R r) r
    change FreeGroup.lift (punctureAssign R r) (punctureIncl r) = _ at h
    rw [h]
    exact inv_mul_cancel _

/-- Interpret the punctured presentation in the old group with the redundant
sheet relation omitted. -/
def punctureToOld : PresentedGroup (punctureRels R r) →* PresentedGroup R :=
  PresentedGroup.toGroup (punctureAssign_lift_rel R r)

/-- Include the old group in the punctured presentation. -/
def oldToPuncture : PresentedGroup R →* PresentedGroup (punctureRels R r) :=
  PresentedGroup.map punctureIncl (fun q hq => Or.inl ⟨q,hq,rfl⟩)

theorem oldToPuncture_mk (q : FreeGroup α) :
    oldToPuncture R r (PresentedGroup.mk R q) =
      PresentedGroup.mk (punctureRels R r) (punctureIncl q) := rfl

theorem oldToPuncture_of (a : α) :
    oldToPuncture R r (PresentedGroup.of a) = PresentedGroup.of (some a) := by
  rw [PresentedGroup.of,oldToPuncture_mk]
  rfl

theorem punctureToOld_of (a : Option α) :
    punctureToOld R r (PresentedGroup.of a) = punctureAssign R r a :=
  PresentedGroup.toGroup.of _

/-- The boundary generator is literally the inverse of the retained word,
not a new unconstrained free generator. -/
theorem puncture_boundary_generator :
    (PresentedGroup.of (rels := punctureRels R r) none) =
      (PresentedGroup.mk (punctureRels R r) (punctureIncl r))⁻¹ := by
  have h := PresentedGroup.one_of_mem (rels := punctureRels R r)
    (show FreeGroup.of none * punctureIncl r ∈ punctureRels R r from Or.inr rfl)
  rw [map_mul] at h
  exact eq_inv_of_mul_eq_one_left h

theorem punctureToOld_comp_oldToPuncture :
    (punctureToOld R r).comp (oldToPuncture R r) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  rw [MonoidHom.comp_apply,oldToPuncture_of,punctureToOld_of]
  rfl

theorem oldToPuncture_comp_punctureToOld :
    (oldToPuncture R r).comp (punctureToOld R r) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  cases a with
  | none =>
    rw [MonoidHom.comp_apply,punctureToOld_of,punctureAssign,map_inv,oldToPuncture_mk]
    exact (puncture_boundary_generator R r).symm
  | some a =>
    rw [MonoidHom.comp_apply,punctureToOld_of,punctureAssign,oldToPuncture_of]
    rfl

/-- Genuine Tietze equivalence for a punctured sheet relation, preserving
all old generators and eliminating the newly defined one. -/
def punctureTietze : PresentedGroup R ≃* PresentedGroup (punctureRels R r) where
  toFun := oldToPuncture R r
  invFun := punctureToOld R r
  left_inv := fun x => DFunLike.congr_fun (punctureToOld_comp_oldToPuncture R r) x
  right_inv := fun x => DFunLike.congr_fun (oldToPuncture_comp_punctureToOld R r) x
  map_mul' := (oldToPuncture R r).map_mul

@[simp] theorem punctureTietze_of (a : α) :
    punctureTietze R r (PresentedGroup.of a) = PresentedGroup.of (some a) :=
  oldToPuncture_of R r a

/-- Adding a relation in the normal closure of the old relation set
does not change its normal closure. -/
theorem normalClosure_insert_of_mem (hr : r ∈ Subgroup.normalClosure R) :
    Subgroup.normalClosure (insert r R) = Subgroup.normalClosure R := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro q hq
    rcases hq with rfl|hq
    · exact hr
    · exact Subgroup.subset_normalClosure hq
  · exact Subgroup.normalClosure_mono (Set.subset_insert _ _)

/-- A redundant sheet relation can be omitted without changing the actual
presented group. -/
def deleteRedundantRelator (hr : r ∈ Subgroup.normalClosure R) :
    PresentedGroup (insert r R) ≃* PresentedGroup R :=
  QuotientGroup.congr _ _ (MulEquiv.refl (FreeGroup α)) (by
    simpa using normalClosure_insert_of_mem R r hr)

/-- Combining normal-closure redundancy with the puncture Tietze move:
the group of the punctured presentation is isomorphic to the original
unpunctured presentation when the removed sheet relator was redundant. -/
def punctureRedundantRelator (hr : r ∈ Subgroup.normalClosure R) :
    PresentedGroup (insert r R) ≃* PresentedGroup (punctureRels R r) :=
  (deleteRedundantRelator R r hr).trans (punctureTietze R r)

#print axioms punctureTietze
#print axioms punctureTietze_of
#print axioms normalClosure_insert_of_mem
#print axioms deleteRedundantRelator
#print axioms punctureRedundantRelator

end RandomThresholds.Pruning
