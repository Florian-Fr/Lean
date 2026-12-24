module

public import TopComb.BurnsideRingLie.KTheoryLocalization.VectorBundleFamily

/-!
# Equivariant vector bundles as retracts of product bundles

Let `G` be a compact Lie group and `X` a compact Hausdorff `G`-space. We compare the complex
`G`-vector bundles over `X`, given by a total space with local trivializations, with the category
`RepresentationBundle G X` of the retracts of the product bundles `X × V` for continuous
representations `V`.

* `EquivariantVectorBundle.toRepresentationBundle`: the functor which chooses a presentation of a
  `G`-vector bundle as a retract of a product bundle;
* `EquivariantVectorBundle.representationBundleEquivalence`: it is an equivalence of categories
  (G. Segal, *Equivariant K-theory*, Publ. Math. IHES 34 (1968), Proposition 2.4).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set Topology
open scoped Classical

namespace TopComb

open BurnsideRing LinearBundle

universe u t

namespace EquivariantVectorBundle

variable {G : Type t} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-! ### Presentations -/

section Presentation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [DistribMulAction G W] [SMulCommClass G ℂ W] [ContinuousSMul G W]
  {E F : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X}

/-- The inclusion of the family of the fibres of `E` in the constant family `V`. -/
def familyIncl (i : E ⟶ trivial ℂ G X V) :
    fibreFamily.obj E ⟶ (fromPointBundle ℂ G X).obj (actionRep G V) :=
  fibreFamily.map i ≫ (fibreFamilyTrivial G X V).hom

/-- The projection of the constant family `V` to the family of the fibres of `E`. -/
def familyProj (r : trivial ℂ G X V ⟶ E) :
    (fromPointBundle ℂ G X).obj (actionRep G V) ⟶ fibreFamily.obj E :=
  (fibreFamilyTrivial G X V).inv ≫ fibreFamily.map r

theorem familyIncl_familyProj (i : E ⟶ trivial ℂ G X V) (r : trivial ℂ G X V ⟶ E)
    (h : i ≫ r = 𝟙 E) : familyIncl i ≫ familyProj r = 𝟙 (fibreFamily.obj E) := by
  rw [familyIncl, familyProj, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, h,
    CategoryTheory.Functor.map_id]

/-- The matrices of a morphism of retracts of product bundles are continuous. -/
theorem regular_familyProj_map_familyIncl (r : trivial ℂ G X V ⟶ E) (f : E ⟶ F)
    (j : F ⟶ trivial ℂ G X W) :
    Regular (familyProj r ≫ fibreFamily.map f ≫ familyIncl j) := by
  have h : familyProj r ≫ fibreFamily.map f ≫ familyIncl j = (fibreFamilyTrivial G X V).inv ≫
      fibreFamily.map (r ≫ f ≫ j) ≫ (fibreFamilyTrivial G X W).hom := by
    simp only [familyProj, familyIncl, Functor.map_comp, Category.assoc]
  rw [h]
  exact (regular_iff_exists_map _).2 ⟨_, rfl⟩

/-- **A retract of a product bundle** as an object of the category `ContinuousBundle G X`. -/
def retractBundle (i : E ⟶ trivial ℂ G X V) (r : trivial ℂ G X V ⟶ E) (h : i ≫ r = 𝟙 E) :
    ContinuousBundle G X where
  family := fibreFamily.obj E
  ambient := actionRep G V
  incl := familyIncl i
  proj := familyProj r
  retract := familyIncl_familyProj i r h
  regular := by
    have h1 := regular_familyProj_map_familyIncl r (𝟙 E) i
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h1

theorem isRepresentationBundle_retractBundle (i : E ⟶ trivial ℂ G X V)
    (r : trivial ℂ G X V ⟶ E) (h : i ≫ r = 𝟙 E) :
    isRepresentationBundle G X (retractBundle i r h) :=
  ⟨actionRep G V, ContinuousBundle.inclusion (retractBundle i r h),
    ContinuousBundle.projection (retractBundle i r h),
    isContinuous_actionRep V, ContinuousBundle.inclusion_projection (retractBundle i r h)⟩

/-- **Morphisms**: for two retracts of product bundles the continuous equivariant maps of the total
spaces are the equivariant families of linear maps with continuous matrices. -/
theorem mem_homGroup_retractBundle_iff (i : E ⟶ trivial ℂ G X V) (r : trivial ℂ G X V ⟶ E)
    (h : i ≫ r = 𝟙 E) (j : F ⟶ trivial ℂ G X W) (s : trivial ℂ G X W ⟶ F) (h' : j ≫ s = 𝟙 F)
    (φ : fibreFamily.obj E ⟶ fibreFamily.obj F) :
    φ ∈ ContinuousBundle.homGroup (retractBundle i r h) (retractBundle j s h') ↔
      ∃ f : E ⟶ F, fibreFamily.map f = φ := by
  constructor
  · intro hφ
    have h1 : Regular (familyProj r ≫ φ ≫ familyIncl j) := hφ
    have h2 : familyProj r ≫ φ ≫ familyIncl j = (fibreFamilyTrivial G X V).inv ≫
        (fibreFamily.map r ≫ φ ≫ fibreFamily.map j) ≫ (fibreFamilyTrivial G X W).hom := by
      simp only [familyProj, familyIncl, Category.assoc]
    rw [h2, regular_iff_exists_map] at h1
    obtain ⟨a, ha⟩ := h1
    refine ⟨i ≫ a ≫ s, ?_⟩
    rw [Functor.map_comp, Functor.map_comp, ha]
    simp only [Category.assoc]
    rw [← Functor.map_comp, h', CategoryTheory.Functor.map_id, Category.comp_id,
      ← Category.assoc, ← Functor.map_comp, h, CategoryTheory.Functor.map_id, Category.id_comp]
  · rintro ⟨f, rfl⟩
    exact regular_familyProj_map_familyIncl r f j

/-- Continuity of a map from a retract to a product bundle. -/
theorem regular_familyProj_map (r : trivial ℂ G X V ⟶ E) (f : E ⟶ trivial ℂ G X W) :
    Regular (familyProj r ≫ fibreFamily.map f ≫ (fibreFamilyTrivial G X W).hom) := by
  have h := regular_familyProj_map_familyIncl r f (𝟙 (trivial ℂ G X W))
  rwa [familyIncl, CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- Continuity of a map from a product bundle to a retract. -/
theorem regular_map_familyIncl (i : E ⟶ trivial ℂ G X V) (f : trivial ℂ G X W ⟶ E) :
    Regular ((fibreFamilyTrivial G X W).inv ≫ fibreFamily.map f ≫ familyIncl i) := by
  have h := regular_familyProj_map_familyIncl (𝟙 (trivial ℂ G X W)) f i
  rwa [familyProj, CategoryTheory.Functor.map_id, Category.comp_id] at h

end Presentation

/-! ### The functor -/

section Functor

variable [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [CompactSpace X] [T2Space X]

/-- A chosen presentation of a `G`-vector bundle as a retract of a product bundle. -/
structure ChosenRetract (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X) where
  /-- The dimension of the representation. -/
  dim : ℕ
  /-- The representation. -/
  rep : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin dim))
  continuous_rep : Continuous rep
  /-- The inclusion. -/
  incl : E ⟶ trivial ℂ G X (LiftedRepresentation.{0} continuous_rep)
  /-- The projection. -/
  proj : trivial ℂ G X (LiftedRepresentation.{0} continuous_rep) ⟶ E
  incl_proj : incl ≫ proj = 𝟙 E

instance (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X) : Nonempty E.ChosenRetract := by
  obtain ⟨n, π, hπ, i, r, h⟩ := E.exists_retract_of_compactLie hG.out
  exact ⟨⟨n, π, hπ, i, r, h⟩⟩

/-- A `G`-vector bundle as an object of the category of the retracts of product bundles, by a chosen
presentation. -/
def toContinuousBundle (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X) : ContinuousBundle G X :=
  let P := Classical.arbitrary E.ChosenRetract
  retractBundle P.incl P.proj P.incl_proj

theorem isRepresentationBundle_toContinuousBundle
    (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X) :
    isRepresentationBundle G X E.toContinuousBundle :=
  let P := Classical.arbitrary E.ChosenRetract
  isRepresentationBundle_retractBundle P.incl P.proj P.incl_proj

theorem mem_homGroup_toContinuousBundle_iff {E F : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X}
    (φ : fibreFamily.obj E ⟶ fibreFamily.obj F) :
    φ ∈ ContinuousBundle.homGroup E.toContinuousBundle F.toContinuousBundle ↔
      ∃ f : E ⟶ F, fibreFamily.map f = φ :=
  let P := Classical.arbitrary E.ChosenRetract
  let Q := Classical.arbitrary F.ChosenRetract
  mem_homGroup_retractBundle_iff P.incl P.proj P.incl_proj Q.incl Q.proj Q.incl_proj φ

variable (G X) in
/-- **The functor from `G`-vector bundles to retracts of product bundles.** The underlying family is
the family of the fibres. -/
def toRepresentationBundle :
    EquivariantVectorBundle.{u, 0, 0, t} ℂ G X ⥤ RepresentationBundle G X where
  obj E := ⟨E.toContinuousBundle, E.isRepresentationBundle_toContinuousBundle⟩
  map f := ObjectProperty.homMk (P := isRepresentationBundle G X)
    ⟨fibreFamily.map f, (mem_homGroup_toContinuousBundle_iff _).2 ⟨f, rfl⟩⟩
  map_id E := ObjectProperty.hom_ext _ (Subtype.ext (fibreFamily.map_id E))
  map_comp f g := ObjectProperty.hom_ext _ (Subtype.ext (fibreFamily.map_comp f g))

instance : (toRepresentationBundle G X).Faithful where
  map_injective {_ _ _ _} h := fibreFamily.map_injective (congrArg Subtype.val
    (congrArg (isRepresentationBundle G X).ι.map h))

instance : (toRepresentationBundle G X).Full where
  map_surjective a := by
    obtain ⟨f, hf⟩ := (mem_homGroup_toContinuousBundle_iff _).1 a.hom.property
    exact ⟨f, ObjectProperty.hom_ext _ (Subtype.ext hf)⟩

omit hG [CompactSpace X] [T2Space X] [ContinuousSMul G X] in
/-- Every object of `RepresentationBundle G X` is a retract of the product bundle of a unitary
representation on a space `ℂⁿ`; here this is stated for the families of the fibres. -/
theorem exists_retract_actionRep (B : RepresentationBundle G X) :
    ∃ (n : ℕ) (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n))) (hπ : Continuous π)
      (j : B.obj.family ⟶
        (fromPointBundle ℂ G X).obj (actionRep G (LiftedRepresentation.{0} hπ)))
      (s : (fromPointBundle ℂ G X).obj (actionRep G (LiftedRepresentation.{0} hπ)) ⟶
        B.obj.family),
      j ≫ s = 𝟙 B.obj.family ∧ Regular (B.obj.proj ≫ j) ∧ Regular (s ≫ B.obj.incl) := by
  obtain ⟨V, i, r, hV, h⟩ := B.property
  obtain ⟨n, π, e, hπ, -, he⟩ := exists_unitary_model V.ρ (FDRep.isContinuous_iff.1 hV)
  let L : V ≃ₗ[ℂ] LiftedRepresentation.{0} hπ :=
    e.trans (LiftedRepresentation.equiv.{0} hπ).symm.toLinearEquiv
  let a : V ≅ actionRep G (LiftedRepresentation.{0} hπ) :=
    LinearEquiv.toFDRepIso (Y := actionRep G (LiftedRepresentation.{0} hπ)) L fun g x =>
      congrArg (LiftedRepresentation.equiv.{0} hπ).symm (he g x)
  let b := (ContinuousBundle.trivial G X).mapIso a
  have h1 : (i ≫ b.hom) ≫ (b.inv ≫ r) = 𝟙 B.obj := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, h]
  refine ⟨n, π, hπ, (i ≫ b.hom).val, (b.inv ≫ r).val, congrArg Subtype.val h1, ?_, ?_⟩
  · have h2 : (B.obj.proj ≫ (i ≫ b.hom).val) ≫ 𝟙 _ = B.obj.proj ≫ (i ≫ b.hom).val :=
      Category.comp_id _
    exact h2 ▸ (Category.assoc B.obj.proj (i ≫ b.hom).val (𝟙 _)).symm ▸ (i ≫ b.hom).property
  · have h2 : 𝟙 _ ≫ (b.inv ≫ r).val ≫ B.obj.incl = (b.inv ≫ r).val ≫ B.obj.incl :=
      Category.id_comp _
    exact h2 ▸ (b.inv ≫ r).property

/-- Two retracts of isomorphic objects which belong to the same idempotent are isomorphic. -/
def isoOfSameIdempotent {C : Type*} [Category* C] {A B D D' : C} (T : D ≅ D') (i : A ⟶ D)
    (r : D ⟶ A) (hi : i ≫ r = 𝟙 A) (j : B ⟶ D') (s : D' ⟶ B) (hj : j ≫ s = 𝟙 B)
    (h : r ≫ i = T.hom ≫ (s ≫ j) ≫ T.inv) : A ≅ B where
  hom := i ≫ T.hom ≫ s
  inv := j ≫ T.inv ≫ r
  hom_inv_id := by
    have h1 : (i ≫ T.hom ≫ s) ≫ j ≫ T.inv ≫ r = i ≫ (T.hom ≫ (s ≫ j) ≫ T.inv) ≫ r := by
      simp only [Category.assoc]
    rw [h1, ← h, Category.assoc, hi, Category.comp_id, hi]
  inv_hom_id := by
    have h1 : (j ≫ T.inv ≫ r) ≫ i ≫ T.hom ≫ s = j ≫ T.inv ≫ (r ≫ i) ≫ T.hom ≫ s := by
      simp only [Category.assoc]
    rw [h1, h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hj, Category.comp_id, hj]

/-- The image of a continuous equivariant idempotent on a product bundle is a vector bundle: every
object of `RepresentationBundle G X` comes from a `G`-vector bundle. -/
theorem exists_iso_toRepresentationBundle (B : RepresentationBundle G X) :
    ∃ E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X,
      Nonempty ((toRepresentationBundle G X).obj E ≅ B) := by
  obtain ⟨n, π, hπ, j, s, hjs, hj, hs⟩ := exists_retract_actionRep B
  let T := fibreFamilyTrivial G X (LiftedRepresentation.{0} hπ)
  have hreg : Regular (s ≫ j) := by
    have h := hs.comp hj
    have h1 : (s ≫ B.obj.incl) ≫ (B.obj.proj ≫ j) = s ≫ (B.obj.incl ≫ B.obj.proj) ≫ j := by
      simp only [Category.assoc]
    rwa [h1, B.obj.retract, Category.id_comp] at h
  have hT : T.inv ≫ (T.hom ≫ (s ≫ j) ≫ T.inv) ≫ T.hom = s ≫ j := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨a, ha⟩ := (regular_iff_exists_map (T.hom ≫ (s ≫ j) ≫ T.inv)).1 (hT.symm ▸ hreg)
  have haa : a ≫ a = a := fibreFamily.map_injective (by
    rw [Functor.map_comp, ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hjs])
  let P := rangeBundle a haa
  let ι : P ⟶ _ := rangeBundleIncl a haa
  let ρ : _ ⟶ P := rangeBundleRestrict a haa
  have h1 : ι ≫ ρ = 𝟙 P := rangeBundleIncl_comp_restrict a haa
  have h2 : ρ ≫ ι = a := rangeBundleRestrict_comp_incl a haa
  let Q := Classical.arbitrary P.ChosenRetract
  let e : fibreFamily.obj P ≅ B.obj.family :=
    isoOfSameIdempotent T (fibreFamily.map ι) (fibreFamily.map ρ)
      (by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id]) j s hjs
      (by rw [← Functor.map_comp, h2, ha])
  have h3 : Regular (familyProj Q.proj ≫ e.hom ≫ B.obj.incl) := by
    have h := (regular_familyProj_map Q.proj ι).comp hs
    have h4 : (familyProj Q.proj ≫ fibreFamily.map ι ≫ T.hom) ≫ s ≫ B.obj.incl =
        familyProj Q.proj ≫ (fibreFamily.map ι ≫ T.hom ≫ s) ≫ B.obj.incl := by
      simp only [Category.assoc]
    exact h4 ▸ h
  have h5 : Regular (B.obj.proj ≫ e.inv ≫ familyIncl Q.incl) := by
    have h := hj.comp (regular_map_familyIncl Q.incl ρ)
    have h4 : (B.obj.proj ≫ j) ≫ T.inv ≫ fibreFamily.map ρ ≫ familyIncl Q.incl =
        B.obj.proj ≫ (j ≫ T.inv ≫ fibreFamily.map ρ) ≫ familyIncl Q.incl := by
      simp only [Category.assoc]
    exact h4 ▸ h
  let e' : P.toContinuousBundle ≅ B.obj :=
    { hom := ⟨e.hom, h3⟩
      inv := ⟨e.inv, h5⟩
      hom_inv_id := Subtype.ext e.hom_inv_id
      inv_hom_id := Subtype.ext e.inv_hom_id }
  exact ⟨P, ⟨ObjectProperty.isoMk _ e'⟩⟩

instance : (toRepresentationBundle G X).EssSurj where
  mem_essImage B := exists_iso_toRepresentationBundle B

instance : (toRepresentationBundle G X).IsEquivalence where

variable (G X) in
/-- **Equivariant vector bundles and retracts of product bundles** (G. Segal, *Equivariant
K-theory*, Proposition 2.4): for a compact Lie group `G` and a compact Hausdorff `G`-space `X`, the
category of the complex `G`-vector bundles over `X` is equivalent to the category of the retracts of
the product bundles `X × V`, where `V` runs over the finite-dimensional continuous representations
of `G`. -/
def representationBundleEquivalence :
    EquivariantVectorBundle.{u, 0, 0, t} ℂ G X ≌ RepresentationBundle G X :=
  (toRepresentationBundle G X).asEquivalence

end Functor

end EquivariantVectorBundle

end TopComb
