import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.PresentedGroup

/-! Indexed free products of actual presentations and injectivity of
subfamilies. This supplies the algebraic normal-form endpoint for point
attachments of graph-of-spaces vertex groups; the geometric presentation
of the attachment space is kept separate. -/
namespace RandomThresholds.Pruning

open Monoid.CoprodI

universe u v
variable {ι : Type u} {α : ι → Type v}

/-- All relators of a disjoint family of presentations, embedded into
the free group on the dependent disjoint union of their alphabets. -/
def indexedRels (R : ∀ i, Set (FreeGroup (α i))) :
    Set (FreeGroup (Σ i, α i)) :=
  ⋃ i, FreeGroup.map (Sigma.mk i) '' R i

variable (R : ∀ i, Set (FreeGroup (α i)))

/-- Canonical generator assignment to the indexed free product of groups. -/
def indexedCoprodAssign (a : Σ i, α i) :
    Monoid.CoprodI (fun i => PresentedGroup (R i)) :=
  of (i := a.1) (PresentedGroup.of a.2)

theorem indexedCoprodAssign_lift_comp (i : ι) :
    (FreeGroup.lift (indexedCoprodAssign R)).comp (FreeGroup.map (Sigma.mk i)) =
      (of (M := fun i => PresentedGroup (R i)) (i := i)).comp (PresentedGroup.mk (R i)) := by
  apply FreeGroup.ext_hom
  intro a
  simp [indexedCoprodAssign,PresentedGroup.of]

theorem indexedCoprodAssign_rel (r : FreeGroup (Σ i, α i)) (hr : r ∈ indexedRels R) :
    FreeGroup.lift (indexedCoprodAssign R) r = 1 := by
  obtain ⟨i,r,hri,rfl⟩ := Set.mem_iUnion.mp hr
  have h := DFunLike.congr_fun (indexedCoprodAssign_lift_comp R i) r
  change FreeGroup.lift (indexedCoprodAssign R) (FreeGroup.map (Sigma.mk i) r) =
    of (M := fun i => PresentedGroup (R i)) (i := i) (PresentedGroup.mk (R i) r) at h
  rw [h,PresentedGroup.one_of_mem hri,map_one]

/-- Map the union presentation to the indexed free product. -/
def indexedToCoprod : PresentedGroup (indexedRels R) →*
    Monoid.CoprodI (fun i => PresentedGroup (R i)) :=
  PresentedGroup.toGroup (indexedCoprodAssign_rel R)

/-- Each component's presentation maps into the union presentation. -/
def indexedFromFactor (i : ι) : PresentedGroup (R i) →* PresentedGroup (indexedRels R) :=
  PresentedGroup.map (FreeGroup.map (Sigma.mk i)) fun r hr =>
    Set.mem_iUnion.mpr ⟨i,r,hr,rfl⟩

/-- Map the indexed free product back to the union presentation. -/
def indexedFromCoprod : Monoid.CoprodI (fun i => PresentedGroup (R i)) →*
    PresentedGroup (indexedRels R) :=
  Monoid.CoprodI.lift (indexedFromFactor R)

@[simp] theorem indexedFromFactor_of (i : ι) (a : α i) :
    indexedFromFactor R i (PresentedGroup.of a) = PresentedGroup.of ⟨i,a⟩ := rfl

@[simp] theorem indexedToCoprod_of (a : Σ i, α i) :
    indexedToCoprod R (PresentedGroup.of a) = indexedCoprodAssign R a :=
  PresentedGroup.toGroup.of _

theorem indexedFromCoprod_comp_indexedToCoprod :
    (indexedFromCoprod R).comp (indexedToCoprod R) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  rintro ⟨i,a⟩
  simp [MonoidHom.comp_apply,indexedFromCoprod,indexedCoprodAssign]

theorem indexedToCoprod_comp_indexedFromCoprod :
    (indexedToCoprod R).comp (indexedFromCoprod R) = MonoidHom.id _ := by
  apply Monoid.CoprodI.ext_hom
  intro i
  apply PresentedGroup.ext
  intro a
  simp [MonoidHom.comp_apply,indexedFromCoprod,indexedCoprodAssign]

/-- The actual indexed union of disjoint presentations is their free
product. This extends the binary Mathlib coprodPresentations theorem. -/
def indexedCoprodPresentations :
    PresentedGroup (indexedRels R) ≃*
      Monoid.CoprodI (fun i => PresentedGroup (R i)) where
  toFun := indexedToCoprod R
  invFun := indexedFromCoprod R
  left_inv := fun x => DFunLike.congr_fun (indexedFromCoprod_comp_indexedToCoprod R) x
  right_inv := fun x => DFunLike.congr_fun (indexedToCoprod_comp_indexedFromCoprod R) x
  map_mul' := (indexedToCoprod R).map_mul

@[simp] theorem indexedCoprodPresentations_of (a : Σ i, α i) :
    indexedCoprodPresentations R (PresentedGroup.of a) =
      of (i := a.1) (PresentedGroup.of a.2) := indexedToCoprod_of R a

section Subfamily

variable (M : ι → Type v) [∀ i, Group (M i)] (S : Set ι)

/-- Include a subfamily into the full indexed free product. -/
def subfamilyInclusion : Monoid.CoprodI (fun i : S => M i.1) →* Monoid.CoprodI M :=
  Monoid.CoprodI.lift fun i => of (i := i.1)

/-- Kill all factors outside S, retaining those in S with their original
factor group structure. This is the normal-form retraction. -/
noncomputable def subfamilyRetraction : Monoid.CoprodI M →*
    Monoid.CoprodI (fun i : S => M i.1) := by
  classical
  exact Monoid.CoprodI.lift fun i =>
    if h : i ∈ S then of (M := fun i : S => M i.1) (i := ⟨i,h⟩) else 1

theorem subfamilyRetraction_leftInverse :
    Function.LeftInverse (subfamilyRetraction M S) (subfamilyInclusion M S) := by
  classical
  have h : (subfamilyRetraction M S).comp (subfamilyInclusion M S) = MonoidHom.id _ := by
    apply Monoid.CoprodI.ext_hom
    intro i
    ext x
    simp [MonoidHom.comp_apply,subfamilyRetraction,subfamilyInclusion,i.2]
  exact fun x => DFunLike.congr_fun h x

/-- No relation from omitted factors can make an existing nontrivial
word trivial. The subgroup consisting of the retained factors injects. -/
theorem subfamilyInclusion_injective :
    Function.Injective (subfamilyInclusion M S) :=
  (subfamilyRetraction_leftInverse M S).injective

end Subfamily

#print axioms indexedCoprodPresentations
#print axioms indexedCoprodPresentations_of
#print axioms subfamilyRetraction_leftInverse
#print axioms subfamilyInclusion_injective

end RandomThresholds.Pruning
