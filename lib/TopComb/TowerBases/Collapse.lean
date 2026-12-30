module

public import TopComb.TowerBases.Generator

/-!
# The relation candidates from Collapse and Generator

An incoming active row is either killed or identified with the representative
of its image. The resulting columns span all relations modulo the relations
inherited from predecessors.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

variable {D : Coordinate X} {A : Generators X} (R : Representative D A)
variable {s t : P}

namespace Representative

/-- Difference from the selected representative, with zero for a collapsed image. -/
def residual (s : P) : A.G.obj s →ₗ[k] (ker A.α).obj s :=
  (LinearMap.id - R.sectionMap s ∘ₗ (A.α.app s).hom).codRestrict
    (LinearMap.ker (A.α.app s).hom) (by
      intro x
      apply LinearMap.mem_ker.mpr
      change (A.α.app s).hom (x - R.sectionMap s ((A.α.app s).hom x)) = 0
      rw [map_sub, R.section_spec, sub_self])

theorem residual_val (s : P) (x : A.G.obj s) :
    (R.residual s x).val = x - R.sectionMap s ((A.α.app s).hom x) := rfl

theorem residual_kernel (x : (ker A.α).obj s) : R.residual s x.val = x := by
  apply Subtype.ext
  rw [residual_val,LinearMap.mem_ker.mp x.property,map_zero,sub_zero]

theorem residual_step (h : t ≤ s) (x : A.G.obj t) :
    R.residual s (structureMap A.G h x) =
      structureMap (ker A.α) h (R.residual t x) +
      R.residual s (structureMap A.G h (R.sectionMap t ((A.α.app t).hom x))) := by
  have he : x = (R.residual t x).val + R.sectionMap t ((A.α.app t).hom x) := by
    rw [residual_val,sub_add_cancel]
  conv_lhs => rw [he, map_add, map_add]
  congr 1
  exact R.residual_kernel (structureMap (ker A.α) h (R.residual t x))

/-- A relation candidate for an incoming simplex from an immediate predecessor. -/
def incoming (h : t ⋖ s) (j : D.index t) :=
  R.residual s (structureMap A.G h.le (R.rowAt t j))

/-- Nonzero columns considered for addition to the relation graph. -/
def candidates (s : P) : Set ((ker A.α).obj s) :=
  {v | v ≠ 0 ∧ ∃ (t : P) (h : t ⋖ s) (j : D.index t), v = R.incoming h j}

theorem collapse (h : t ⋖ s) (j : D.index t)
    (hz : structureMap X h.le (D.basis t j) = 0) :
    (R.incoming h j).val = structureMap A.G h.le (R.rowAt t j) := by
  unfold incoming rowAt
  rw [residual_val,app_structureMap,R.image,hz,map_zero,sub_zero]

theorem identify (h : t ⋖ s) (j : D.index t) (l : D.index s)
    (he : structureMap X h.le (D.basis t j) = D.basis s l) :
    (R.incoming h j).val = structureMap A.G h.le (R.rowAt t j) - R.rowAt s l := by
  unfold incoming
  rw [residual_val,app_structureMap,show (A.α.app t).hom (R.rowAt t j) = _ from R.image t j,
    he,section_basis]

theorem propagated (h : t ≤ s) (j : D.index t) :
    structureMap A.G h (R.rowAt t j) = A.graded.columns.basis s
      ⟨(R.rep t j).val,(R.rep t j).property.trans h⟩ :=
  A.graded.columns.map_basis_of_mem h _ (R.rep t j).property _

theorem candidate_edge {x : (ker A.α).obj s} (hx : x ∈ R.candidates s) :
    Edge (A.graded.columns.basis s) x.val := by
  obtain ⟨hne,t,h,j,rfl⟩ := hx
  rcases D.transition h.le j with hz | ⟨l,he⟩
  · exact .inl ⟨_,(R.collapse h j hz).trans (R.propagated h.le j)⟩
  · rw [R.identify h j l he, R.propagated h.le]
    refine .inr ⟨_,R.rep s l,?_,rfl⟩
    intro hrow
    apply hne
    apply Subtype.ext
    rw [R.identify h j l he, R.propagated h.le, hrow]
    exact sub_self _

theorem born_residual (hc : Cover A.α) (ha : Simplicial D A)
    (i : Available A s) (hi : A.graded.birth i.val = s) :
    R.residual s (A.graded.columns.basis s i) = 0 := by
  apply Subtype.ext
  rw [residual_val]
  rcases ha s i with he | ⟨j,he⟩
  · exact ((birth_iff (i := i) hc).mp hi (he.symm ▸ (rad X s).zero_mem)).elim
  have hf : i = R.rep s j := distinct_at_birth hc hi (he.trans (R.image s j).symm)
  rw [he,section_basis,hf]
  exact sub_self _

theorem candidates_span [Finite P] (hc : Cover A.α) (ha : Simplicial D A) (s : P) :
    rad (ker A.α) s ⊔ Submodule.span k (R.candidates s) = ⊤ := by
  let U := rad (ker A.α) s ⊔ Submodule.span k (R.candidates s)
  have hu : ⊤ ≤ U.comap (R.residual s) := by
    rw [← (A.graded.columns.basis s).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases (show A.graded.birth i.val ≤ s from i.2).eq_or_lt with he | hl
    · rw [R.born_residual hc ha i he]
      exact U.zero_mem
    · obtain ⟨t,ht,h⟩ := exists_le_covBy_of_lt hl
      have hy := A.graded.columns.map_basis_of_mem h.le i.val ht i.2
      rw [← hy,R.residual_step]
      refine U.add_mem (le_sup_left (a := rad (ker A.α) s) (from_below h.lt _)) ?_
      rcases ha t ⟨_,ht⟩ with hz | ⟨j,hj⟩
      · rw [hz,map_zero,map_zero,map_zero]
        exact U.zero_mem
      · rw [hj,section_basis]
        change R.incoming h j ∈ U
        by_cases he : R.incoming h j = 0
        · rw [he]; exact U.zero_mem
        exact (show Submodule.span k (R.candidates s) ≤ U from le_sup_right)
          (Submodule.subset_span ⟨he,t,h,j,rfl⟩)
  refine top_unique fun x _ => ?_
  rw [← R.residual_kernel x]
  exact hu (show x.val ∈ (⊤ : Submodule k (A.G.obj s)) from trivial)

end Representative

end TopComb.TowerBases
