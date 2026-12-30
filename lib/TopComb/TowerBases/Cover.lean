module

public import TopComb.TowerBases.Selected

/-!
# Selecting the columns of a projective cover

Retain representatives of a basis modulo the images from smaller grades.
One surjection from the principal summands born at those columns suffices.
This selection applies to simplex generators, relations and syzygies.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

/-- A family of local columns, independent and spanning modulo inherited columns. -/
structure Choice (X : Diagram P k) where
  /-- Indices at a given grade. -/
  index : P → Type u
  finite : ∀ s, Finite (index s)
  /-- Representatives of the quotient basis. -/
  value : ∀ s, index s → X.obj s
  /-- The graded quotient bases. -/
  basis : ∀ s, Basis (index s) k (X.obj s ⧸ rad X s)
  image : ∀ s i, (rad X s).mkQ (value s i) = basis s i

theorem select_columns (hx : IsPointwiseFinite X) (S : ∀ s, Set (X.obj s))
    (hs : ∀ s, rad X s ⊔ Submodule.span k (S s) = ⊤) :
    ∃ C : Choice X, ∀ s i, C.value s i ∈ S s := by
  let v (s : P) : S s → (X.obj s ⧸ rad X s) := (rad X s).mkQ ∘ Subtype.val
  let I (s : P) := (exists_linearIndependent' k (v s)).choose
  let a (s : P) : I s → S s := (exists_linearIndependent' k (v s)).choose_spec.choose
  have hspan (s : P) :
      Submodule.span k (Set.range (v s ∘ a s)) = Submodule.span k (Set.range (v s)) :=
    (exists_linearIndependent' k (v s)).choose_spec.choose_spec.2.1
  have hli (s : P) : LinearIndependent k (v s ∘ a s) :=
    (exists_linearIndependent' k (v s)).choose_spec.choose_spec.2.2
  have ht (s : P) : ⊤ ≤ Submodule.span k (Set.range (v s ∘ a s)) := by
    rw [hspan, show Set.range (v s) = (rad X s).mkQ '' S s from by
      simp [v, Set.range_comp], ← Submodule.map_span,
      (Submodule.map_mkQ_eq_top _ _).mpr (hs s)]
  have hf (s : P) : Finite (I s) := by
    have := hx s
    exact (hli s).finite
  exact ⟨⟨I,hf,fun s i => (a s i).val, fun s => Basis.mk (hli s) (ht s),
    fun s i => (Basis.mk_apply (hli s) (ht s) i).symm⟩,fun s i => (a s i).property⟩

theorem onto_of_local [Finite P] (f : X ⟶ Y)
    (hf : ∀ s, rad Y s ⊔ LinearMap.range (f.app s).hom = ⊤) : Onto f := by
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    have h : rad Y s ≤ LinearMap.range (f.app s).hom := by
      refine rad_le.mpr fun t ht x => ?_
      obtain ⟨y,rfl⟩ := ih t ht x
      exact ⟨_,app_structureMap f ht.le y⟩
    exact LinearMap.range_eq_top.mp ((sup_eq_right.mpr h).symm.trans (hf s))

namespace Choice

variable [Finite P] (C : Choice X)

/-- Sums of elementary projectives attached to the selected columns. -/
def source : Diagram P k :=
  barcodeModule k (fun i : Σ s, C.index s => Set.Ici i.1)

/-- Birth grades of the columns. -/
def grade : Grading C.source := by
  have := C.finite
  let _ := Fintype.ofFinite P
  let _ := fun s => Fintype.ofFinite (C.index s)
  exact ⟨Σ s,C.index s, inferInstance, Sigma.fst, barcodeDecomposition k _⟩

/-- The morphism given by the local columns. -/
def aug : C.source ⟶ X := C.grade.extend (fun i => C.value i.1 i.2)

/-- Standard vector in the source at its birth. -/
def unit (s : P) (i : C.index s) : C.source.obj s :=
  C.grade.columns.basis s ⟨⟨s,i⟩, le_rfl⟩

theorem aug_unit (s : P) (i : C.index s) : (C.aug.app s).hom (C.unit s i) = C.value s i :=
  (C.grade.extend_basis (Y := X) _ s ⟨s,i⟩ le_rfl).trans (structureMap_refl X s _)

theorem onto : Onto C.aug := by
  refine onto_of_local _ fun s => (Submodule.map_mkQ_eq_top _ _).mp ?_
  refine top_unique ?_
  rw [← (C.basis s).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨_,C.aug_unit s i⟩,C.image s i⟩

theorem cover : Cover C.aug := by
  refine ⟨C.onto, fun s => ?_⟩
  let L := (C.basis s).constr k (C.unit s)
  let D := L ∘ₗ ((rad X s).mkQ ∘ₗ (C.aug.app s).hom)
  have he : (rad C.source s).mkQ ∘ₗ D = (rad C.source s).mkQ := by
    refine (C.grade.columns.basis s).ext ?_
    rintro ⟨⟨t,i⟩,ht⟩
    change t ≤ s at ht
    rcases ht.eq_or_lt with rfl | h
    · change (rad C.source _).mkQ (L ((rad X _).mkQ ((C.aug.app _).hom (C.unit _ i)))) = _
      rw [C.aug_unit, C.image, Basis.constr_basis]
      rfl
    · let y := C.unit t i
      rw [← C.grade.columns.map_basis_of_mem h.le ⟨t,i⟩ le_rfl h.le]
      change (rad C.source s).mkQ (L ((rad X s).mkQ
        ((C.aug.app s).hom (structureMap C.source h.le y)))) = _
      have hz : (rad X s).mkQ (structureMap X h.le ((C.aug.app t).hom y)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (from_below h _)
      rw [app_structureMap, hz, map_zero, map_zero]
      exact ((Submodule.Quotient.mk_eq_zero _).mpr (from_below h y)).symm
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← he]
  simp only [D, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

/-- The chosen projective cover as an augmentation. -/
def generators : Generators X := ⟨C.source,C.grade,C.aug,C.onto⟩

end Choice

end TopComb.TowerBases
