module

public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Cup
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Compl

@[expose] public section

/-!
# The ambient comparison for the singular complement sequence

The pair used to form the connecting map for two complements subdivides both
its ambient chains and its subobject chains. The ambient cover consists of
two copies of the whole space. Dropping this redundant restriction therefore
gives the small singular pair in the original ambient space.
-/

noncomputable section

open CategoryTheory Limits Simplicial TopCat

universe w v u

namespace TopComb

/-- The comparison from the pair with two copies of the whole space in its ambient
cover to the small pair in the original ambient space. -/
def singularComplementPairComparison {X : TopCat.{w}} (A B : Set X) :
    smallSingularPair (Set.subset_univ A) (Set.subset_univ B) ⟶
      (X.smallSingularSubcomplex ![A, B]).pair := by
  let h : X.smallSingularSubcomplex ![A, B] ≤
      X.smallSingularSubcomplex ![(Set.univ : Set X), Set.univ] :=
    smallSingularSubcomplex_mono X (Fin.forall_fin_two.2 ⟨Set.subset_univ A, Set.subset_univ B⟩)
  exact SSetPair.homMk (𝟙 _) (X.smallSingularSubcomplex ![(Set.univ : Set X), Set.univ]).ι
    ((Category.id_comp _).trans (SSet.Subcomplex.homOfLE_ι h).symm)

@[simp]
theorem singularComplementPairComparison_left {X : TopCat.{w}} (A B : Set X) :
    (singularComplementPairComparison A B).left = 𝟙 (X.smallSingularSubcomplex ![A, B]).toSSet :=
  rfl

@[simp]
theorem singularComplementPairComparison_right {X : TopCat.{w}} (A B : Set X) :
    (singularComplementPairComparison A B).right =
      (X.smallSingularSubcomplex ![(Set.univ : Set X), Set.univ]).ι :=
  rfl

/-- The comparison induces an isomorphism on the relative cohomology of the small pairs. -/
theorem isIso_homologyMap_cochainComplexMap_singularComplementPairComparison
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{w} C]
    (R M : C) (k : Type*) [Ring k] [Linear k C] {X : TopCat.{w}} (A B : Set X) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSetPair.cochainComplexMap (R := R) (k := k) (M := M) (singularComplementPairComparison A B)) n) := by
  have hleft : IsIso (singularComplementPairComparison A B).left := by
    exact (singularComplementPairComparison_left A B).symm ▸ IsIso.id _
  have hright : IsIso (singularComplementPairComparison A B).right := by
    have (n : SimplexCategoryᵒᵖ) : IsIso ((singularComplementPairComparison A B).right.app n) := by
      change IsIso (((X.smallSingularSubcomplex ![(Set.univ : Set X), Set.univ]).ι).app n)
      apply (isIso_iff_bijective _).2
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      exact (mem_smallSingularSubcomplex_iff _ _ _).2 ⟨0, Set.subset_univ _⟩
    exact NatIso.isIso_of_isIso_app _
  have hcoeffLeft : IsIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (singularComplementPairComparison A B).left) := by
    exact Functor.map_isIso _ _
  have hcoeffRight : IsIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (singularComplementPairComparison A B).right) :=
    Functor.map_isIso _ _
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (singularComplementPairComparison A B).left) :=
    quasiIso_of_isIso _
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (singularComplementPairComparison A B).right) :=
    quasiIso_of_isIso _
  have := SSetPair.quasiIso_cochainComplexMap (R := R) (k := k) (M := M)
    (singularComplementPairComparison A B)
  infer_instance


/-- Remove the ambient copy of the whole space from the pair of unions. -/
abbrev normalizedUnionPairIso {X : TopCat.{w}} (A B : Set X) :
    TopPair.ofInclusion (Set.union_subset_union (Set.subset_univ A) (Set.subset_univ B)) ≅
      TopPair.ofSubset (A ∪ B) :=
  TopPair.ofInclusionIsoOfSubset _ (fun x => Set.mem_union_left _ (Set.mem_univ x)) (fun _ => Iff.rfl)

/-- Enlarging the small complement subcomplex to all chains in the union
commutes with the ambient comparison. -/
theorem singularComplementPairComparison_comp_toUnion {X : TopCat.{w}} (A B : Set X) :
    singularComplementPairComparison A B ≫ smallSingularSubcomplexPairToUnion A B =
      smallSingularPairToUnion (Set.subset_univ A) (Set.subset_univ B) ≫
        TopPair.toSSetPair.map (normalizedUnionPairIso A B).hom := by
  apply MorphismProperty.Arrow.Hom.ext
  · have h₂ : TopPair.Hom.snd (normalizedUnionPairIso A B).hom = 𝟙 (TopCat.of ↥(A ∪ B)) := by
      ext x
      exact Subtype.ext (TopPair.ofInclusionIsoOfSubset_hom_snd_apply _ _ x)
    simp only [MorphismProperty.Comma.comp_left, singularComplementPairComparison_left,
      TopPair.toSSetPair_map_left]
    have hL : (smallSingularSubcomplexPairToUnion A B).left = smallSingularSubcomplexToUnion A B :=
      smallSingularSubcomplexPairToUnion_left A B
    have hR : (smallSingularPairToUnion (Set.subset_univ A) (Set.subset_univ B)).left =
        smallSingularSubcomplexToUnion A B := rfl
    exact (congrArg (𝟙 (X.smallSingularSubcomplex ![A, B]).toSSet ≫ ·) hL).trans <|
      (Category.id_comp _).trans <| (Category.comp_id _).symm.trans <|
      (congrArg (smallSingularSubcomplexToUnion A B ≫ ·)
        ((congrArg TopCat.toSSet.map h₂).trans (TopCat.toSSet.map_id _)).symm).trans <|
      congrArg (· ≫ TopCat.toSSet.map (TopPair.Hom.snd (normalizedUnionPairIso A B).hom)) hR.symm
  · have h₂ : TopPair.Hom.fst (normalizedUnionPairIso A B).hom =
        TopCat.ofHom (ContinuousMap.subtypeVal ((Set.univ : Set X) ∪ Set.univ)) := by
      ext x
      exact TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ x
    simp only [MorphismProperty.Comma.comp_right, singularComplementPairComparison_right,
      smallSingularSubcomplexPairToUnion_right, TopPair.toSSetPair_map_right]
    change (X.smallSingularSubcomplex ![(Set.univ : Set X), Set.univ]).ι ≫ 𝟙 _ =
      smallSingularSubcomplexToUnion _ _ ≫ TopCat.toSSet.map (TopPair.Hom.fst (normalizedUnionPairIso A B).hom)
    exact (Category.comp_id _).trans <| (smallSingularSubcomplexToUnion_comp _ _).symm.trans <|
      congrArg (_ ≫ ·) (congrArg TopCat.toSSet.map h₂).symm

section SquareComparison

variable {X : TopCat.{w}} {A B : Set X}

/-- The normalized pair of the intersection for an ambient cover by two copies of the whole space. -/
abbrev normalizedInterPairIso (A B : Set X) :
    TopPair.ofInclusion (Set.inter_subset_inter (Set.subset_univ A) (Set.subset_univ B)) ≅
      TopPair.ofSubset (A ∩ B) :=
  TopPair.ofInclusionIsoOfSubset _ (fun x => Set.mem_inter (Set.mem_univ x) (Set.mem_univ x)) (fun _ => Iff.rfl)

/-- The normalized pair of one subspace in the whole ambient space. -/
abbrev normalizedSidePairIso (A : Set X) : TopPair.ofInclusion (Set.subset_univ A) ≅ TopPair.ofSubset A :=
  TopPair.ofInclusionIsoOfSubset _ Set.mem_univ (fun _ => Iff.rfl)

/-- Inclusion of one of the subspaces into another, with the ambient simplicial set fixed. -/
abbrev singularComplementPairInclusion {A B : Set X} (h : A ⊆ B) :
    TopPair.toSSetPair.obj (TopPair.ofSubset A) ⟶ TopPair.toSSetPair.obj (TopPair.ofSubset B) :=
  TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h)

@[simp]
theorem singularComplementPairInclusion_left {A B : Set X} (h : A ⊆ B) :
    (singularComplementPairInclusion h).left = toSSet.map (ofHom (ContinuousMap.inclusion h)) := by
  rw [TopPair.toSSetPair_map_left]
  congr 1
  ext x
  exact Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ x)

@[simp]
theorem singularComplementPairInclusion_right {A B : Set X} (h : A ⊆ B) :
    (singularComplementPairInclusion h).right = 𝟙 (toSSet.obj X) :=
  (congrArg toSSet.map (TopPair.ofSubsetMap_fst (𝟙 X) h)).trans (toSSet.map_id X)

theorem mono_singularComplementPairInclusion_left {A B : Set X} (h : A ⊆ B) :
    Mono (singularComplementPairInclusion h).left := by
  rw [singularComplementPairInclusion_left]
  exact Functor.map_mono _ _

theorem mono_singularComplementPairInclusion_right {A B : Set X} (h : A ⊆ B) :
    Mono (singularComplementPairInclusion h).right :=
  (singularComplementPairInclusion_right h).symm ▸ inferInstanceAs (Mono (𝟙 (toSSet.obj X)))

attribute [local instance] mono_singularComplementPairInclusion_left mono_singularComplementPairInclusion_right
  TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_left TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_right

/-- Map a pair into the direct small pair when its subspace is contained in one cover member. -/
abbrev singularSmallComplementPairInclusion (A B : Set X) {C : Set X} {i : Fin 2}
    (h : C ⊆ ![A, B] i) : TopPair.toSSetPair.obj (TopPair.ofSubset C) ⟶
      (X.smallSingularSubcomplex ![A, B]).pair :=
  SSetPair.homMk (toSmallSingularSubcomplex ![A, B] h) (𝟙 _)
    ((toSmallSingularSubcomplex_ι _ h).trans (Category.comp_id _).symm)

/-- The subspace square of the same-ambient singular complement pairs is a pushout. -/
theorem singularComplementSquare_isPushout_left (A B : Set X) : IsPushout
    (singularComplementPairInclusion (Set.inter_subset_left : A ∩ B ⊆ A)).left
    (singularComplementPairInclusion (Set.inter_subset_right : A ∩ B ⊆ B)).left
    (singularSmallComplementPairInclusion A B (i := 0) (Matrix.cons_val_zero A ![B]).superset).left
    (singularSmallComplementPairInclusion A B (i := 1)
      ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset).left := by
  rw [singularComplementPairInclusion_left, singularComplementPairInclusion_left]
  exact isPushout_toSSet_inter_smallSingularSubcomplex A B

/-- The ambient square of the same-ambient singular complement pairs consists of identities. -/
theorem singularComplementSquare_isPushout_right (A B : Set X) : IsPushout
    (singularComplementPairInclusion (Set.inter_subset_left : A ∩ B ⊆ A)).right
    (singularComplementPairInclusion (Set.inter_subset_right : A ∩ B ⊆ B)).right
    (singularSmallComplementPairInclusion A B (i := 0) (Matrix.cons_val_zero A ![B]).superset).right
    (singularSmallComplementPairInclusion A B (i := 1)
      ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset).right := by
  rw [singularComplementPairInclusion_right, singularComplementPairInclusion_right]
  exact IsPushout.of_id_fst (f := 𝟙 (toSSet.obj X))

/-- The connecting map of the same-ambient singular square, with its output in the small pair. -/
def singularSmallComplementMayerVietorisδ {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    (A B : Set X) (n : ℕ) : (TopPair.ofSubset (A ∩ B)).singularCohomology R k M n ⟶
      (((X.smallSingularSubcomplex ![A, B]).pair.chainComplex R).linearYonedaObj k M).homology (n + 1) := by
  letI := mono_singularComplementPairInclusion_left (Set.inter_subset_left : A ∩ B ⊆ A)
  letI := mono_singularComplementPairInclusion_right (Set.inter_subset_left : A ∩ B ⊆ A)
  exact SSetPair.mayerVietorisCochainδ R k M
    (singularComplementSquare_isPushout_left A B)
    (singularComplementSquare_isPushout_right A B) n (n + 1) rfl

/-- The left edge of the square commutes with removing the full ambient subsets. -/
theorem normalizedInterToLeft (A B : Set X) :
    TopCat.interToLeftMap (Set.subset_univ A) (Set.subset_univ B) ≫ (normalizedSidePairIso A).hom =
      (normalizedInterPairIso A B).hom ≫ TopPair.ofSubsetMap (𝟙 X) Set.inter_subset_left := by
  exact TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom
    (hst := Set.inter_subset_inter (Set.subset_univ A) (Set.subset_univ B)) (hst' := Set.subset_univ A)
    (fun x => Set.mem_inter (Set.mem_univ x) (Set.mem_univ x)) Set.mem_univ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    Set.inter_subset_left (fun _ hx => hx.1) Set.inter_subset_left

/-- The right edge of the square commutes with removing the full ambient subsets. -/
theorem normalizedInterToRight (A B : Set X) :
    TopCat.interToRightMap (Set.subset_univ A) (Set.subset_univ B) ≫ (normalizedSidePairIso B).hom =
      (normalizedInterPairIso A B).hom ≫ TopPair.ofSubsetMap (𝟙 X) Set.inter_subset_right := by
  exact TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom
    (hst := Set.inter_subset_inter (Set.subset_univ A) (Set.subset_univ B)) (hst' := Set.subset_univ B)
    (fun x => Set.mem_inter (Set.mem_univ x) (Set.mem_univ x)) Set.mem_univ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    Set.inter_subset_right (fun _ hx => hx.2) Set.inter_subset_right

/-- Both inclusions into the small singular pair commute with the ambient comparison. -/
theorem toSmallSingularPair_comp_singularComplementPairComparison (A B : Set X)
    {D : Set X} {i : Fin 2} (hX : Set.univ ⊆ ![(Set.univ : Set X), Set.univ] i)
    (hD : D ⊆ ![A, B] i) :
    toSmallSingularPair (Set.subset_univ A) (Set.subset_univ B) (Set.subset_univ D) hX hD ≫
        singularComplementPairComparison A B =
      TopPair.toSSetPair.map (normalizedSidePairIso D).hom ≫ singularSmallComplementPairInclusion A B hD := by
  apply MorphismProperty.Arrow.Hom.ext
  · have hDId : TopPair.Hom.snd (normalizedSidePairIso D).hom = 𝟙 (TopCat.of ↥D) := by
      ext x
      exact Subtype.ext (TopPair.ofInclusionIsoOfSubset_hom_snd_apply _ _ x)
    have hleft : (TopPair.toSSetPair.map (normalizedSidePairIso D).hom).left =
        𝟙 (toSSet.obj (TopCat.of ↥D)) :=
      (congrArg toSSet.map hDId).trans (toSSet.map_id _)
    exact (congrArg (toSmallSingularSubcomplex ![A, B] hD ≫ ·)
      (singularComplementPairComparison_left A B)).trans <| (Category.comp_id _).trans <|
      (Category.id_comp _).symm.trans <| congrArg (· ≫ toSmallSingularSubcomplex ![A, B] hD) hleft.symm
  · have hDIncl : TopPair.Hom.fst (normalizedSidePairIso D).hom =
        ofHom (ContinuousMap.subtypeVal (Set.univ : Set X)) := by
      ext x
      exact TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ x
    exact (congrArg (toSmallSingularSubcomplex ![Set.univ, Set.univ] hX ≫ ·)
      (singularComplementPairComparison_right A B)).trans <|
      (toSmallSingularSubcomplex_ι _ hX).trans <| (Category.comp_id _).symm.trans <|
      congrArg (· ≫ 𝟙 (toSSet.obj X)) (congrArg toSSet.map hDIncl).symm

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- The small-cochain boundary for the original square with ambient subsets `univ`. -/
def singularUnivPairMayerVietorisδ (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    (A B : Set X) (n : ℕ) :
    (TopPair.ofInclusion (Set.inter_subset_inter (Set.subset_univ A) (Set.subset_univ B))).singularCohomology R k M n ⟶
      ((((smallSingularPair (Set.subset_univ A) (Set.subset_univ B))).chainComplex R).linearYonedaObj k M).homology
        (n + 1) :=
  SSetPair.mayerVietorisCochainδ R k M
    (t := TopPair.toSSetPair.map (TopCat.interToLeftMap (Set.subset_univ A) (Set.subset_univ B)))
    (isPushout_toSmallSingularPair_left (Set.subset_univ A) (Set.subset_univ B))
    (isPushout_toSmallSingularPair_right (Set.subset_univ A) (Set.subset_univ B)) n (n + 1) rfl

/-- The cochain connecting map commutes with the normalization of the square
that removes the two redundant ambient subsets. -/
theorem singularSmallComplementMayerVietorisδ_comp_pairComparison
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (A B : Set X) (n : ℕ) :
    singularSmallComplementMayerVietorisδ R k M A B n ≫
        HomologicalComplex.homologyMap (SSetPair.cochainComplexMap (singularComplementPairComparison A B)) (n + 1) =
      TopPair.singularCohomologyMap (normalizedInterPairIso A B).hom n ≫
        singularUnivPairMayerVietorisδ R k M A B n := by
  let hA : A ⊆ (Set.univ : Set X) := Set.subset_univ A
  let hB : B ⊆ (Set.univ : Set X) := Set.subset_univ B
  have ht : TopPair.toSSetPair.map (TopCat.interToLeftMap hA hB) ≫
        TopPair.toSSetPair.map (normalizedSidePairIso A).hom =
      TopPair.toSSetPair.map (normalizedInterPairIso A B).hom ≫
        singularComplementPairInclusion Set.inter_subset_left := by
    rw [← CategoryTheory.Functor.map_comp, normalizedInterToLeft, CategoryTheory.Functor.map_comp]
  have hl : TopPair.toSSetPair.map (TopCat.interToRightMap hA hB) ≫
        TopPair.toSSetPair.map (normalizedSidePairIso B).hom =
      TopPair.toSSetPair.map (normalizedInterPairIso A B).hom ≫
        singularComplementPairInclusion Set.inter_subset_right := by
    rw [← CategoryTheory.Functor.map_comp, normalizedInterToRight, CategoryTheory.Functor.map_comp]
  rw [singularSmallComplementMayerVietorisδ, singularUnivPairMayerVietorisδ]
  have := mono_singularComplementPairInclusion_left (Set.inter_subset_left : A ∩ B ⊆ A)
  have := mono_singularComplementPairInclusion_right (Set.inter_subset_left : A ∩ B ⊆ A)
  exact SSetPair.mayerVietorisCochainδ_naturality R k M
    (isPushout_toSmallSingularPair_left hA hB) (isPushout_toSmallSingularPair_right hA hB)
    (TopPair.toSSetPair.map (normalizedInterPairIso A B).hom)
    (TopPair.toSSetPair.map (normalizedSidePairIso A).hom)
    (TopPair.toSSetPair.map (normalizedSidePairIso B).hom)
    (singularComplementPairComparison A B)
    (singularComplementSquare_isPushout_left A B) (singularComplementSquare_isPushout_right A B)
    ht hl
    (toSmallSingularPair_comp_singularComplementPairComparison A B (i := 0)
      (Matrix.cons_val_zero _ _).superset (Matrix.cons_val_zero _ _).superset)
    (toSmallSingularPair_comp_singularComplementPairComparison A B (i := 1)
      ((Matrix.cons_val_one _ _).trans (Matrix.cons_val_zero _ _)).superset
      ((Matrix.cons_val_one _ _).trans (Matrix.cons_val_zero _ _)).superset) n (n + 1) rfl

/-- The same-ambient small boundary computes the singular cohomology boundary
for the two pairs `(X,A)` and `(X,B)`. -/
theorem singularSmallComplementMayerVietorisδ_eq
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    singularSmallComplementMayerVietorisδ R k M A B n =
      TopPair.singularCohomologyMap (normalizedInterPairIso A B).hom n ≫
        singularCohomologyPairMayerVietorisδ R k M (Set.subset_univ A) (Set.subset_univ B)
          isOpen_univ isOpen_univ (hA.preimage continuous_subtype_val)
          (hB.preimage continuous_subtype_val) n (n + 1) rfl ≫
        TopPair.singularCohomologyMap (normalizedUnionPairIso A B).inv (n + 1) ≫
        HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (smallSingularSubcomplexPairToUnion A B)) (n + 1) := by
  let comparison := HomologicalComplex.homologyMap
    (SSetPair.cochainComplexMap (R := R) (k := k) (M := M) (singularComplementPairComparison A B)) (n + 1)
  have : IsIso comparison := isIso_homologyMap_cochainComplexMap_singularComplementPairComparison R M k A B (n + 1)
  have hcompare :
      HomologicalComplex.homologyMap
        (SSetPair.cochainComplexMap (smallSingularSubcomplexPairToUnion A B)) (n + 1) ≫ comparison =
      TopPair.singularCohomologyMap (normalizedUnionPairIso A B).hom (n + 1) ≫
        HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (smallSingularPairToUnion (Set.subset_univ A) (Set.subset_univ B))) (n + 1) := by
    have h := congrArg
      (fun f => HomologicalComplex.homologyMap (SSetPair.cochainComplexMap (R := R) (k := k) (M := M) f) (n + 1))
      (singularComplementPairComparison_comp_toUnion A B)
    simpa only [comparison, SSetPair.cochainComplexMap_comp,
      HomologicalComplex.homologyMap_comp, TopPair.singularCohomologyMap_eq] using h
  have hiso : TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (normalizedUnionPairIso A B).inv (n + 1) ≫
      TopPair.singularCohomologyMap (normalizedUnionPairIso A B).hom (n + 1) = 𝟙 _ :=
    ((TopPair.singularCohomologyFunctor R k M (n + 1)).mapIso (normalizedUnionPairIso A B).op).inv_hom_id
  apply (cancel_mono comparison).1
  rw [singularSmallComplementMayerVietorisδ_comp_pairComparison, Category.assoc, Category.assoc,
    Category.assoc, hcompare, ← Category.assoc
      (TopPair.singularCohomologyMap (normalizedUnionPairIso A B).inv (n + 1)), hiso, Category.id_comp]
  exact congrArg (TopPair.singularCohomologyMap (normalizedInterPairIso A B).hom n ≫ ·)
    (singularCohomologyPairMayerVietorisδ_comp_homologyMap R k M (Set.subset_univ A) (Set.subset_univ B)
      isOpen_univ isOpen_univ (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
      n (n + 1) rfl).symm

/-- The cohomology connecting map for closed supports agrees with the boundary
of the same-ambient small singular pair after the two De Morgan identifications. -/
theorem singularSmallComplementMayerVietorisδ_eq_compl
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    {S T : Set X} (hS : IsClosed S) (hT : IsClosed T) (n : ℕ) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (Set.compl_union S T).ge) n ≫
        singularSmallComplementMayerVietorisδ R k M Sᶜ Tᶜ n =
      singularCohomologyComplMayerVietorisδ R k M hS hT n (n + 1) rfl ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (Set.compl_inter S T).ge) (n + 1) ≫
        HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (smallSingularSubcomplexPairToUnion Sᶜ Tᶜ)) (n + 1) := by
  have hin : (normalizedInterPairIso Sᶜ Tᶜ).hom ≫
      TopPair.ofSubsetMap (𝟙 X) (Set.compl_union S T).ge = (interComplPairIso S T).hom := by
    apply TopPair.hom_ext_of_fst
    change TopPair.Hom.fst (normalizedInterPairIso Sᶜ Tᶜ).hom ≫
      TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 X) (Set.compl_union S T).ge) =
        TopPair.Hom.fst (interComplPairIso S T).hom
    refine (congrArg (_ ≫ ·) (TopPair.ofSubsetMap_fst _ _)).trans ((Category.comp_id _).trans ?_)
    exact TopCat.ext fun x => (TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ x).trans
      (TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ x).symm
  have hout : (normalizedUnionPairIso Sᶜ Tᶜ).hom ≫
      TopPair.ofSubsetMap (𝟙 X) (Set.compl_inter S T).ge = (unionComplPairIso S T).hom := by
    apply TopPair.hom_ext_of_fst
    change TopPair.Hom.fst (normalizedUnionPairIso Sᶜ Tᶜ).hom ≫
      TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 X) (Set.compl_inter S T).ge) =
        TopPair.Hom.fst (unionComplPairIso S T).hom
    refine (congrArg (_ ≫ ·) (TopPair.ofSubsetMap_fst _ _)).trans ((Category.comp_id _).trans ?_)
    exact TopCat.ext fun x => (TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ x).trans
      (TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ x).symm
  have houtInv : TopPair.ofSubsetMap (𝟙 X) (Set.compl_inter S T).ge ≫
      (unionComplPairIso S T).inv = (normalizedUnionPairIso Sᶜ Tᶜ).inv := by
    rw [Iso.comp_inv_eq, Iso.eq_inv_comp, hout]
  rw [singularSmallComplementMayerVietorisδ_eq R k M _ _ hS.isOpen_compl hT.isOpen_compl,
    singularCohomologyComplMayerVietorisδ_def R k M hS hT n (n + 1) rfl,
    ← TopPair.singularCohomologyMap_comp_assoc (R := R) (k := k) (M := M), hin]
  simp only [Category.assoc, ← TopPair.singularCohomologyMap_comp_assoc (R := R) (k := k) (M := M), houtInv]

end SquareComparison

end TopComb
