module

public import TopComb.Algebra.CategoryModules.EIKTheory

/-!
# Functoriality of K-groups for extension and splitting

We record the compatibility with automorphisms as well as objects. This ensures the maps
descend through the Whitehead relations, which remember automorphisms of the generators.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {k : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ]

/-- The image of any representable automorphism is a representable automorphism up to
conjugacy, or is an automorphism of a zero object. -/
def PreservesRepresentableAutos
    (T : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (Λᵒᵖ ⥤ ModuleCat.{u} R)) : Prop :=
  ∀ (x : Γ) (a : x ≅ x), IsZero (T.obj (freeYoneda R x)) ∨
    ∃ (y : Λ) (b : y ≅ y) (e : T.obj (freeYoneda R x) ≅ freeYoneda R y),
      T.map ((freeYonedaFunctor R Γ).map a.hom) ≫ e.hom =
        e.hom ≫ (freeYonedaFunctor R Λ).map b.hom

variable {T : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (Λᵒᵖ ⥤ ModuleCat.{u} R)}

namespace EIKGenerator

/-- The image of a generator by a functor preserving the underlying module conditions. -/
def map (h : PreservesFreeGenerators T) (A : EIKGenerator k R Γ) : EIKGenerator k R Λ where
  obj := T.obj A.obj
  finite := h.finitelyGenerated A.finite
  projective := h.projective A.projective
  free hk := h.free (A.free hk)
  aut := T.mapIso A.aut
  trivial hk := by rw [Functor.mapIso_hom, A.trivial hk, T.map_id]

theorem signed_map [T.Additive] (h : PreservesFreeGenerators T) (ht : PreservesRepresentableAutos T)
    {A : EIKGenerator k R Γ} (ha : A.signed) :
    IsZero (T.obj A.obj) ∨ (map h A).signed := by
  obtain ⟨x, a, e, he⟩ := ha
  rcases ht x a with hz | ⟨y, b, d, hd⟩
  · exact Or.inl (hz.of_iso (T.mapIso e))
  right
  refine ⟨y, b, T.mapIso e ≪≫ d, ?_⟩
  rcases he with he | he
  · left
    change T.map A.aut.hom ≫ T.map e.hom ≫ d.hom =
      (T.map e.hom ≫ d.hom) ≫ (freeYonedaFunctor R Λ).map b.hom
    rw [← Category.assoc, ← T.map_comp, he, T.map_comp, Category.assoc, hd, Category.assoc]
  · right
    change T.map A.aut.hom ≫ T.map e.hom ≫ d.hom =
      -((T.map e.hom ≫ d.hom) ≫ (freeYonedaFunctor R Λ).map b.hom)
    rw [← Category.assoc, ← T.map_comp, he, T.map_neg, T.map_comp, Preadditive.neg_comp,
      Category.assoc, hd, Category.assoc]

end EIKGenerator

namespace EIKGroup

open EIKGenerator

variable [T.Additive] (h : PreservesFreeGenerators T) (ht : PreservesRepresentableAutos T)

include ht in
theorem map_relations (r : FreeAbelianGroup (EIKGenerator k R Γ)) (hr : EIKRelation r) :
    FreeAbelianGroup.lift (fun A => cls (A.map h)) r = 0 := by
  cases hr with
  | iso A B e he =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    refine cls_iso (A := A.map h) (B := B.map h) (T.mapIso e) ?_
    exact (T.map_comp _ _).symm.trans ((congrArg T.map he).trans (T.map_comp _ _))
  | zero A hz =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact cls_zero (A := A.map h) (h.zero hz)
  | split A B C i p hip hs hi hp =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    refine cls_split (A := A.map h) (B := B.map h) (C := C.map h)
      (i := T.map i) (p := T.map p) (hip := by erw [← T.map_comp, hip, T.map_zero]; rfl)
      (hs.map T) ?_ ?_
    · exact (T.map_comp _ _).symm.trans ((congrArg T.map hi).trans (T.map_comp _ _))
    · exact (T.map_comp _ _).symm.trans ((congrArg T.map hp).trans (T.map_comp _ _))
  | reduced A hk hf =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact relation (.reduced (A.map h) hk (h.free hf))
  | compose A hk a =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    refine Eq.trans ?_ (cls_compose (A.map h) hk (T.mapIso a))
    refine cls_iso (A := (A.withAut hk (A.aut ≪≫ a)).map h)
      (B := (A.map h).withAut hk ((A.map h).aut ≪≫ T.mapIso a)) (Iso.refl _) ?_
    change T.map (A.aut.hom ≫ a.hom) ≫ 𝟙 _ = 𝟙 _ ≫ T.map A.aut.hom ≫ T.map a.hom
    simp
  | signed A hk ha =>
    rw [FreeAbelianGroup.lift_apply_of]
    rcases signed_map h ht ha with hz | hs
    · exact cls_zero (A := A.map h) hz
    · exact relation (.signed _ hk hs)
  | identity A hk he =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact relation (.identity (A.map h) hk ((congrArg T.map he).trans (T.map_id _)))

/-- An additive functor satisfying the generator hypotheses acts on all seven groups. -/
def map : EIKGroup k R Γ →+ EIKGroup k R Λ :=
  lift (fun A => cls (A.map h)) (map_relations h ht)

@[simp]
theorem map_cls (A : EIKGenerator k R Γ) : map h ht (cls A) = cls (A.map h) :=
  lift_cls _ _ _

end EIKGroup

section Auto

variable (R)

/-- The representable isomorphisms for the splitting functor respect postcomposition by
an automorphism, transported by conjugacy to the one-object category. -/
theorem splitting_preservesRepresentableAutos [IsEICategory Γ] (x : Γ) :
    PreservesRepresentableAutos (splitting R x) := by
  classical
  intro y a
  by_cases h : Nonempty (x ≅ y)
  · let e := h.some
    let b : pointObj x ≅ pointObj x :=
      ⟨InducedCategory.homMk (e.hom ≫ a.hom ≫ e.inv),
        InducedCategory.homMk (e.hom ≫ a.inv ≫ e.inv),
        InducedCategory.hom_ext (by simp), InducedCategory.hom_ext (by simp)⟩
    refine Or.inr ⟨pointObj x, b, splittingFreeYonedaIso R e, ?_⟩
    ext z : 2
    apply ModuleCat.hom_ext
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_)
    change splitFreeYonedaMap e (Finsupp.lmapDomain R R (fun f => f ≫ a.hom)
      (Finsupp.single g 1)) =
      Finsupp.lmapDomain R R (fun f => f ≫ b.hom) (splitFreeYonedaMap e (Finsupp.single g 1))
    have hg := IsEICategory.isIso_of_isIso_comp g e.inv (IsEICategory.isIso_of_endo _)
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, splitFreeYonedaMap_single,
      splitFreeYonedaMap_single, ite_eq_left (by infer_instance), ite_eq_left hg,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    exact InducedCategory.hom_ext (by simp [b])
  · exact Or.inl ((Functor.isZero_iff _).2 fun z => ModuleCat.isZero_iff_subsingleton.2
      (splitting_freeYoneda_isZero ⟨h ∘ Nonempty.intro⟩ z))

/-- The canonical extension of a representable isomorphism intertwines automorphisms. -/
theorem induction_preservesRepresentableAutos (F : Γ ⥤ Λ) :
    PreservesRepresentableAutos (inductionFunctor R F) := by
  intro x a
  let Y := freeYoneda R x
  let Z := freeYoneda R (F.obj x)
  let T := inductionFunctor R F
  let U := restrictionFunctor R F
  let E := inductionFreeYonedaHomEquiv (R := R) F x
  let g : T.obj Y ⟶ Z := E Z (𝟙 Z)
  let f : Z ⟶ T.obj Y := (E (T.obj Y)).symm (𝟙 _)
  have h₁ : g ≫ f = 𝟙 _ := by
    have e : E (T.obj Y) (𝟙 Z ≫ f) = g ≫ f := inductionFreeYonedaHomEquiv_comp F x _ _
    rw [← e, Category.id_comp]
    exact (E _).apply_symm_apply _
  have h₂ : f ≫ g = 𝟙 _ := by
    apply (E Z).injective
    have e : E Z (f ≫ g) = E _ f ≫ g := inductionFreeYonedaHomEquiv_comp F x _ _
    have h : E _ f = 𝟙 _ := (E _).apply_symm_apply _
    rw [e, h, Category.id_comp]
  refine Or.inr ⟨F.obj x, F.mapIso a, ⟨g, f, h₁, h₂⟩, ?_⟩
  let adj := indAdjunction (R := R) F
  apply (adj.homEquiv Y Z).injective
  change adj.homEquiv Y Z (T.map ((freeYonedaFunctor R Γ).map a.hom) ≫ g) =
    adj.homEquiv Y Z (g ≫ (freeYonedaFunctor R Λ).map (F.map a.hom))
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  let t := adj.homEquiv Y Z g
  have ht : t.app (op x) (Finsupp.single (𝟙 x) 1) = Finsupp.single (𝟙 (F.obj x)) 1 := by
    have e : t = (freeYonedaHomEquiv (U.obj Z) x).symm
        (Finsupp.single (𝟙 (F.obj x)) 1) := (adj.homEquiv Y Z).apply_symm_apply _
    rw [e]
    exact (freeYonedaHomEquiv _ x).apply_symm_apply _
  apply freeYoneda_hom_ext
  change t.app (op x) (Finsupp.lmapDomain R R (fun f => f ≫ a.hom)
      (Finsupp.single (𝟙 x) 1)) =
    Finsupp.lmapDomain R R (fun f => f ≫ F.map a.hom)
      (t.app (op x) (Finsupp.single (𝟙 x) 1))
  have h := ConcreteCategory.congr_hom (t.naturality a.hom.op) (Finsupp.single (𝟙 x) 1)
  have h' : t.app (op x) (Finsupp.lmapDomain R R (fun f => a.hom ≫ f)
      (Finsupp.single (𝟙 x) 1)) =
    Finsupp.lmapDomain R R (fun f => F.map a.hom ≫ f)
      (t.app (op x) (Finsupp.single (𝟙 x) 1)) := h
  simpa [ht] using h'

end Auto

end TopComb
