module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
public import TopComb.Homology.RelativeSuspension

/-!
# External products of two pairs in singular homology

The shuffle map for a pair and a space descends in the second variable by
the degreewise splitting of the chains of a subspace. The target is the
singular chain complex of the product relative to the union of its two faces.
No excision hypothesis on this union is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TauCeti TauCeti.TopTriple

universe w v u

namespace TopComb.RelativeProduct

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {X Y : TopCat.{w}} (A : Set X) (B : Set Y)
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (R S : C)

/-- The subspace `A × Y ∪ X × B` of `X × Y`. -/
def base : Set (TopCat.of (X × Y)) := {z | z.1 ∈ A ∨ z.2 ∈ B}

/-- The product of the pairs `(X, A)` and `(Y, B)`. -/
abbrev pair : TopPair.{w} := TopPair.ofSubset (base A B)

/-- The inclusion `(X × Y, A × Y) ⟶ (X × Y, A × Y ∪ X × B)`. -/
def leftIncl : TopPair.ofSubset (fst X Y ⁻¹' A) ⟶ pair A B :=
  TopPair.ofSubsetMap (𝟙 (X ⊗ Y)) fun _ h ↦ Or.inl h

/-- The product on chains before quotienting out the chains of `B`. -/
def raw :
    (TopPair.ofSubset A).singularChainComplex R ⊗ (TopCat.toSSet.obj Y).chainComplex S ⟶
      (pair A B).singularChainComplex (R ⊗ S) :=
  TopCat.shuffleRel X Y A R S ≫ TopPair.singularChainComplexMap (leftIncl A B) (R ⊗ S)

/-- The map `(X × B, A × B) ⟶ (X × Y, A × Y ∪ X × B)` factors through the base. -/
def face : TopPair.ofSubset (fst X (TopCat.of B) ⁻¹' A) ⟶ pair A B :=
  TopPair.ofSubsetMap (𝟙 X ⊗ₘ (TopPair.ofSubset B).map) fun z _ ↦ Or.inr z.2.2

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
/-- A map whose ambient map factors through the base induces zero on relative chains. -/
theorem map_zero_of_factor {P Q : TopPair.{w}} (f : P ⟶ Q) (g : P.fst ⟶ Q.snd)
    (h : TopPair.Hom.fst f = g ≫ Q.map) (T : C) :
    TopPair.singularChainComplexMap f T = 0 := by
  apply (cancel_epi (P.singularChainComplexπ T)).mp
  rw [← TopPair.singularChainComplexπ_pair_naturality, h, comp_zero]
  have he : SSet.chainComplexMap (TopCat.toSSet.map (g ≫ Q.map)) T =
      SSet.chainComplexMap (TopCat.toSSet.map g) T ≫
        SSet.chainComplexMap (TopCat.toSSet.map Q.map) T := by
    rw [Functor.map_comp]
    exact ((SSet.chainComplexFunctor C).obj T).map_comp _ _
  exact ((he =≫ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (TopPair.chainComplexMap_comp_singularChainComplexπ Q T)).trans comp_zero)))

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
theorem face_zero (T : C) : TopPair.singularChainComplexMap (face A B) T = 0 := by
  let g : X ⊗ TopCat.of B ⟶ (pair A B).snd :=
    TopCat.ofHom ⟨fun z ↦ ⟨(z.1, z.2.1), Or.inr z.2.2⟩, by fun_prop⟩
  exact map_zero_of_factor (face A B) g (TopPair.ofSubsetMap_fst _ _) T

/-- Naturality of the one-sided shuffle in the second space. -/
theorem shuffleRel_right {Z : TopCat.{w}} (g : Z ⟶ Y) :
    (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map g) S) ≫ TopCat.shuffleRel X Y A R S =
      TopCat.shuffleRel X Z A R S ≫ TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (𝟙 X ⊗ₘ g)
          (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 X) g (Set.mapsTo_id A))) (R ⊗ S) := by
  have hn := TopCat.shuffleRel_naturality X Z A R S (𝟙 X) (Set.mapsTo_id A) g
  have hid : TopPair.ofSubsetMap (𝟙 X) (Set.mapsTo_id A) = 𝟙 (TopPair.ofSubset A) :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _)
  rw [hid, TopPair.singularChainComplexMap_id] at hn
  exact hn

/-- The chains coming from `B` have zero product in the relative target. -/
theorem raw_zero :
    (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map (TopPair.ofSubset B).map) S) ≫
      raw A B R S = 0 := by
  unfold raw
  erw [← Category.assoc, shuffleRel_right A R S (Y := Y) (TopPair.ofSubset B).map, Category.assoc, ← TopPair.singularChainComplexMap_comp]
  have h : TopPair.ofSubsetMap (𝟙 X ⊗ₘ (TopPair.ofSubset B).map)
      (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 X) _ (Set.mapsTo_id A)) ≫ leftIncl A B =
      face A B := by
    apply TopPair.hom_ext_of_fst
    erw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, leftIncl, TopPair.ofSubsetMap_fst,
      face, TopPair.ofSubsetMap_fst]
    rfl
  erw [h, face_zero, comp_zero]

omit [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
/-- Tensoring the pair sequence of `(Y, B)` with the chains of `(X, A)` is exact. -/
theorem shortExact :
    (tensorLeftShortComplex ((TopPair.ofSubset A).singularChainComplex R)
      ((TopPair.ofSubset B).singularChainComplexShortComplex S)).ShortExact :=
  shortExact_tensorLeftShortComplex _
    ((TopPair.ofSubset B).shortExact_singularChainComplexShortComplex S)

/-- The relative shuffle for two pairs. -/
def shuffle :
    (TopPair.ofSubset A).singularChainComplex R ⊗ (TopPair.ofSubset B).singularChainComplex S ⟶
      (pair A B).singularChainComplex (R ⊗ S) :=
  have hs := shortExact A B R S
  have := hs.epi_g
  hs.exact.gIsCokernel.desc (CokernelCofork.ofπ _ (raw_zero A B R S))

/-- The two-pair shuffle descends from the one-pair shuffle. -/
theorem id_tensor_π_shuffle :
    (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
      (TopPair.ofSubset B).singularChainComplexπ S) ≫ shuffle A B R S = raw A B R S :=
  have hs := shortExact A B R S
  have := hs.epi_g
  hs.exact.gIsCokernel.fac _ WalkingParallelPair.one

end TopComb.RelativeProduct
