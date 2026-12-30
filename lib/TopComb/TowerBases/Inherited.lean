module

public import TopComb.TowerBases.Scan

/-!
# The inherited edges in the cycle test

At a new grade the union of the predecessor forests spans the radical
of the relation space. Thus the decision to accept a relation can be
made using only that union and the rows already accepted at this grade.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

/-- The union of transported column sets over the immediate predecessors. -/
def inherited (F : ∀ t, Set (X.obj t)) (s : P) : Set (X.obj s) :=
  {z | ∃ (t : P) (h : t ⋖ s) (x : X.obj t), x ∈ F t ∧ z = structureMap X h.le x}

theorem inherited_span [Finite P] (F : ∀ t, Set (X.obj t))
    (hf : ∀ t, Submodule.span k (F t) = ⊤) (s : P) :
    Submodule.span k (inherited F s) = rad X s := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨t,h,x,_,rfl⟩
    exact from_below h.lt _
  · refine rad_le.mpr fun t h x => ?_
    obtain ⟨u,htu,hus⟩ := exists_le_covBy_of_lt h
    have hc : ⊤ ≤ (Submodule.span k (inherited F s)).comap (structureMap X hus.le) := by
      rw [← hf u]
      exact Submodule.span_le.mpr fun z hz => Submodule.subset_span ⟨u,hus,z,hz,rfl⟩
    rw [← structureMap_structureMap X htu hus.le x]
    exact hc (Submodule.mem_top (x := structureMap X htu x))

theorem edge_map (A : Grading X) {s t : P} (h : t ≤ s) {x : X.obj t}
    (hx : Edge (A.columns.basis t) x) :
    Edge (A.columns.basis s) (structureMap X h x) := by
  rcases hx with ⟨⟨i,hi⟩,rfl⟩|⟨⟨i,hi⟩,⟨j,hj⟩,hne,rfl⟩
  · exact .inl ⟨_,A.columns.map_basis_of_mem h i hi (le_trans hi h)⟩
  · rw [map_sub,A.columns.map_basis_of_mem h i hi (le_trans hi h),
      A.columns.map_basis_of_mem h j hj (le_trans hj h)]
    exact .inr ⟨_,_,fun he => by
      have hh := congrArg Subtype.val he
      exact hne (Subtype.ext hh),rfl⟩

theorem edge_at_grade {A : Grading X} {B : Grading Y} {p : Y ⟶ X}
    (h : Incidence A B p) {s : P} {i : B.Labels} (hi : B.birth i ≤ s) :
    Edge (A.columns.basis s) ((p.app s).hom (B.columns.basis s ⟨i,hi⟩)) := by
  have he := edge_map A hi (h i)
  rwa [← app_structureMap, B.columns.map_basis_of_mem hi i le_rfl hi] at he

variable {D : Coordinate X} {A : Generators X} (C : Representative D A)

/-- Collapse and Generator use exactly the connectivity test on the union
of predecessor forests and the accepted edges at this grade. -/
theorem scan_test [Finite P] (F : ∀ t, Set ((ker A.α).obj t))
    (hf : ∀ t, Submodule.span k (F t) = ⊤)
    (he : ∀ t x, x ∈ F t → Edge (A.graded.columns.basis t) x.val)
    (s : P) (accepted : Set ((ker A.α).obj s)) (ha : accepted ⊆ C.candidates s)
    (x : (ker A.α).obj s) (i j : Option (Available A s))
    (hx : x.val = vertex (A.graded.columns.basis s) i - vertex (A.graded.columns.basis s) j) :
    (rad (ker A.α) s).mkQ x ∈ Submodule.span k ((rad (ker A.α) s).mkQ '' accepted) ↔
      Joined (A.graded.columns.basis s)
        (((incl A.α).app s).hom '' (inherited F s ∪ accepted)) i j := by
  refine cycle_test (A.graded.columns.basis s) (LinearMap.ker (A.α.app s).hom)
    _ (inherited F s) accepted (inherited_span _ hf s) ?_ x i j hx
  rintro y (⟨t,h,z,hz,rfl⟩|hy)
  · exact edge_map A.graded h.le (he t z hz)
  · exact C.candidate_edge (ha hy)

end TopComb.TowerBases
