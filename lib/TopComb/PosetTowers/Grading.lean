module

public import TopComb.PosetTowers.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

/-!
# Principal summands of a persistence module

Definition 6 and the lifting property used in Section 3 of arXiv:2505.08755.
A graded basis is a decomposition into principal upsets. To lift a map,
choose preimages of the columns at their birth grades.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

variable {X Y Z : Diagram P k}

/-- A finite sum of the elementary projectives of Definition 6 of arXiv:2505.08755. -/
structure Grading (X : Diagram P k) where
  /-- Column labels. -/
  Labels : Type u
  finite : Finite Labels
  /-- Birth grade of each column. -/
  birth : Labels → P
  /-- At each grade the available columns form compatible bases. -/
  columns : IntervalDecomposition X (fun a => Set.Ici (birth a))

namespace Grading

variable (A : Grading X) (B : Grading Y)

include A in
theorem pointwise : IsPointwiseFinite X := by
  have := A.finite
  exact fun s => Module.Finite.of_basis (A.columns.basis s)

/-- Split the available columns of a concatenation into two groups. -/
def split (s : P) :
    {i // s ∈ Set.Ici (Sum.elim A.birth B.birth i)} ≃
      ({i // s ∈ Set.Ici (A.birth i)} ⊕ {i // s ∈ Set.Ici (B.birth i)}) where
  toFun
    | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
    | ⟨.inr i, h⟩ => .inr ⟨i, h⟩
  invFun
    | .inl i => ⟨.inl i.val, i.2⟩
    | .inr i => ⟨.inr i.val, i.2⟩
  left_inv := by rintro ⟨i | i, _⟩ <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- Direct sums of projective modules are projective. -/
def sum : Grading (pair X Y) where
  Labels := A.Labels ⊕ B.Labels
  finite := by
    have ha := A.finite
    have hb := B.finite
    let _ := Fintype.ofFinite A.Labels
    let _ := Fintype.ofFinite B.Labels
    infer_instance
  birth := Sum.elim A.birth B.birth
  columns := {
    basis := fun s => ((A.columns.basis s).prod (B.columns.basis s)).reindex (A.split B s).symm
    map_basis_of_mem := by
      intro s t h i hs ht
      erw [Basis.reindex_apply, Basis.reindex_apply]
      cases i with
      | inl i =>
        apply Prod.ext
        · exact (congrArg (structureMap X h)
            (Basis.prod_apply_inl_fst (A.columns.basis s) (B.columns.basis s) ⟨i, hs⟩)).trans
            ((A.columns.map_basis_of_mem h i hs ht).trans
              (Basis.prod_apply_inl_fst (A.columns.basis t) (B.columns.basis t) ⟨i, ht⟩).symm)
        · exact (congrArg (structureMap Y h)
            (Basis.prod_apply_inl_snd (A.columns.basis s) (B.columns.basis s) ⟨i, hs⟩)).trans
            ((map_zero _).trans
              (Basis.prod_apply_inl_snd (A.columns.basis t) (B.columns.basis t) ⟨i, ht⟩).symm)
      | inr i =>
        apply Prod.ext
        · exact (congrArg (structureMap X h)
            (Basis.prod_apply_inr_fst (A.columns.basis s) (B.columns.basis s) ⟨i, hs⟩)).trans
            ((map_zero _).trans
              (Basis.prod_apply_inr_fst (A.columns.basis t) (B.columns.basis t) ⟨i, ht⟩).symm)
        · exact (congrArg (structureMap Y h)
            (Basis.prod_apply_inr_snd (A.columns.basis s) (B.columns.basis s) ⟨i, hs⟩)).trans
            ((B.columns.map_basis_of_mem h i hs ht).trans
              (Basis.prod_apply_inr_snd (A.columns.basis t) (B.columns.basis t) ⟨i, ht⟩).symm)
    map_basis_of_notMem := fun h _ hs ht => (ht (le_trans hs h)).elim }

/-- A choice of image for each generator defines a natural morphism. -/
def extend (w : ∀ i, Y.obj (A.birth i)) : X ⟶ Y :=
  let E (s : P) : X.obj s →ₗ[k] Y.obj s := (A.columns.basis s).constr k
    (fun i => structureMap Y (s := A.birth i.val) (t := s) i.property (w i.val))
  homMk _ _ E (by
      intro s t h x
      refine LinearMap.congr_fun (f := E t ∘ₗ structureMap X h)
        (g := structureMap Y h ∘ₗ E s)
        ((A.columns.basis s).ext ?_) x
      rintro ⟨i, hi⟩
      simp only [E, LinearMap.comp_apply]
      rw [A.columns.map_basis_of_mem h i hi (le_trans hi h), Basis.constr_basis,
        Basis.constr_basis]
      exact (structureMap_structureMap _ _ _ _).symm)

theorem extend_basis (w : ∀ i, Y.obj (A.birth i)) (s) (i) (hi : A.birth i ≤ s) :
    ((A.extend (Y := Y) w).app s).hom (A.columns.basis s ⟨i, hi⟩) =
      structureMap Y hi (w i) := by
  rw [extend, homMk_app, Basis.constr_basis]

include A in
/-- Any morphism with image in the range of `g` lifts through `g`. -/
theorem factor (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : ∀ s x, (f.app s).hom x ∈ LinearMap.range (g.app s).hom) :
    ∃ b : X ⟶ Y, ∀ s x, (g.app s).hom ((b.app s).hom x) = (f.app s).hom x := by
  have h' (i) : ∃ y, (g.app (A.birth i)).hom y =
      (f.app (A.birth i)).hom (A.columns.basis (A.birth i) ⟨i, le_rfl⟩) := h _ _
  choose w hw using h'
  refine ⟨A.extend (Y := Y) w, fun s x => ?_⟩
  refine LinearMap.congr_fun (f := (g.app s).hom ∘ₗ ((A.extend (Y := Y) w).app s).hom)
    (g := (f.app s).hom) ((A.columns.basis s).ext ?_) x
  rintro ⟨i, hi⟩
  rw [LinearMap.comp_apply, extend_basis, app_structureMap, hw, ← app_structureMap,
    A.columns.map_basis_of_mem hi i le_rfl hi]

end Grading

end TopComb.PosetTowers
