module

public import TopComb.TowerWork.Marked
public import TopComb.ForestResolution.Computation
public import TopComb.TowerBases.Inherited

/-!
# Computing the tests from the predecessor forests

The inherited edges span the old relations. The linear projection onto
the chosen representatives fixes every target of a candidate edge.
Consequently the component marking test applies to Collapse and Generator.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}
variable [Finite P] (A : Presentation X)

/-- The incidence vectors selected at a grade, viewed in the kernel of
the augmentation. -/
def treeRows (s : P) : Set ((ker A.R.α).obj s) :=
  {v | v.val ∈ column A.R.rel A.R.p s '' A.F.tree s}

theorem rows_span (s : P) : Submodule.span k (treeRows A s) = ⊤ := by
  let L := ((incl A.R.α).app s).hom
  have he : column A.R.rel A.R.p s '' A.F.tree s ⊆ L '' treeRows A s := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨⟨_,A.R.first.zero s (unit _ s i)⟩,⟨i,hi,rfl⟩,rfl⟩
  have hs := (A.F.full s).trans (Submodule.span_mono he)
  rw [A.R.first s, ← Submodule.map_span] at hs
  apply top_unique
  intro x _
  obtain ⟨z,hz,hzx⟩ := hs x.property
  exact (show z = x from Subtype.ext hzx) ▸ hz

theorem inherited_edge (s : P) (x : (ker A.R.α).obj s)
    (hx : x ∈ inherited (treeRows A) s) :
    Edge (A.R.graded.columns.basis s) x.val := by
  rcases hx with ⟨t,h,y,⟨i,hi,he⟩,rfl⟩
  apply edge_map A.R.graded h.le
  change Edge _ y.val
  rw [← he,column,unit_eq _ (A.F.tree_present hi)]
  exact edge_at_grade A.graphic.2.2 _

/-- Projection to live representatives, with vanishing simplices sent to zero. -/
def proj (s : P) := (A.reps.sectionMap s).comp (A.R.α.app s).hom

omit [Finite P] in
/-- All candidates have the required representative endpoint. -/
theorem toRep (s : P) (x : (ker A.R.α).obj s) (hx : x ∈ A.reps.candidates s) :
    ∃ a b, ToRep (A.R.graded.columns.basis s) (LinearMap.ker (A.R.α.app s).hom)
      (proj A s) x a b := by
  obtain ⟨_,t,h,i,rfl⟩ := hx
  rcases A.basis.transition h.le i with hz | ⟨j,he⟩
  · refine ⟨some ⟨(A.reps.rep t i).val,(A.reps.rep t i).property.trans h.le⟩,none,?_,?_⟩
    · rw [A.reps.collapse h i hz,A.reps.propagated]
      simp [vertex]
    · exact map_zero _
  · refine ⟨some ⟨(A.reps.rep t i).val,(A.reps.rep t i).property.trans h.le⟩,
      some (A.reps.rep s j),?_,?_⟩
    · rw [A.reps.identify h i j he,A.reps.propagated]
      rfl
    · change A.reps.sectionMap s ((A.R.α.app s).hom (A.reps.rowAt s j)) = A.reps.rowAt s j
      rw [show (A.R.α.app s).hom (A.reps.rowAt s j) = _ from A.reps.image s j,
        A.reps.section_basis]

omit [Finite P] in
theorem projected_zero (s : P) (x : (ker A.R.α).obj s) : proj A s x.val = 0 := by
  rw [proj,LinearMap.comp_apply,LinearMap.mem_ker.mp x.property,map_zero]

/-- The component identifiers for this grade do not depend on which rows
have already been tested. -/
def sameComponent (s : P) :=
  Joined (A.R.graded.columns.basis s)
    (((incl A.R.α).app s).hom '' inherited (treeRows A) s)

theorem test (s : P) (x : (ker A.R.α).obj s)
    (i j : Option (Available A.R.toGenerators s))
    (hx : ToRep (A.R.graded.columns.basis s) (LinearMap.ker (A.R.α.app s).hom)
      (proj A s) x i j)
    (S : Set ((ker A.R.α).obj s))
    (start : (ker A.R.α).obj s → Option (Available A.R.toGenerators s))
    (hs : ∀ y ∈ S, ∃ b, ToRep (A.R.graded.columns.basis s)
      (LinearMap.ker (A.R.α.app s).hom) (proj A s) y (start y) b) :
    (rad (ker A.R.α) s).mkQ x ∈ Submodule.span k ((rad (ker A.R.α) s).mkQ '' S) ↔
      sameComponent A s i j ∨ ∃ y ∈ S, sameComponent A s i (start y) := by
  have hm := inherited_span (treeRows A) (rows_span A) s
  refine Iff.trans (mark_test _ _ _ _ _ hm (inherited_edge A s) (projected_zero A s)
    x i j hx S start hs) ?_
  have he := same_iff _ _ _ _ hm (inherited_edge A s)
  exact or_congr (he _ _) (exists_congr fun _ => and_congr_right fun _ => he _ _)

end TopComb.TowerWork
