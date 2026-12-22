module

public import TopComb.Homology.CrossPairs

/-!
# Product of a pair and a triple

Shuffle multiplication by chains of a pair compares the sequence of the
other pair with the triple of the product. This supplies the morphism of
short exact sequences used in the signed boundary formula.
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

variable {B} {D : Set Y} (h : D ⊆ B)

include h in
theorem base_mono : base A D ⊆ base A B := fun _ hz ↦ hz.imp_right (@h _)

/-- The triple `(X × Y, A × Y ∪ X × B, A × Y ∪ X × D)`. -/
abbrev triple : TopTriple.{w} := TopTriple.ofSubset (base_mono A h)

/-- The inclusion `(X, A) × (B, D) ⟶ (A × Y ∪ X × B, A × Y ∪ X × D)`. -/
def innerIncl :
    pair A (RelativeSuspension.subQ B D) ⟶ innerPair.obj (triple A h) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun z ↦ ⟨(z.1, z.2.1), Or.inr z.2.2⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun z ↦ ⟨(z.1.1, z.1.2.1), by
      rcases z.2 with ha | hd
      exacts [Or.inl ha, Or.inr hd]⟩, by fun_prop⟩) rfl

theorem inner_square :
    leftIncl A (RelativeSuspension.subQ B D) ≫ innerIncl A h ≫ innerToTotal.app (triple A h) =
      TopPair.ofSubsetMap (𝟙 X ⊗ₘ (TopPair.ofSubset B).map)
        (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 X) _ (Set.mapsTo_id A)) ≫ leftIncl A D := by
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, leftIncl,
    TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, leftIncl, TopPair.ofSubsetMap_fst]
  rfl

theorem outer_square :
    leftIncl A D ≫ totalToOuter.app (triple A h) = leftIncl A B := by
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, leftIncl, TopPair.ofSubsetMap_fst, leftIncl,
    TopPair.ofSubsetMap_fst]
  rfl

/-- The inner square on chains. The upper arrow ignores chains in `D`. -/
theorem raw_inner :
    (raw A (RelativeSuspension.subQ B D) R S ≫
        TopPair.singularChainComplexMap (innerIncl A h) (R ⊗ S)) ≫
          TopPair.singularChainComplexMap (innerToTotal.app (triple A h)) (R ⊗ S) =
      (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map (TopPair.ofSubset B).map) S) ≫
        raw A D R S := by
  unfold raw
  erw [← Category.assoc _ (TopCat.shuffleRel X Y A R S),
    shuffleRel_right A R S (Y := Y) (TopPair.ofSubset B).map]
  erw [Category.assoc, Category.assoc, Category.assoc (TopCat.shuffleRel X _ A R S),
    ← TopPair.singularChainComplexMap_comp, ← TopPair.singularChainComplexMap_comp,
    ← TopPair.singularChainComplexMap_comp, inner_square]
  rfl

/-- The outer square on chains is the descent relation of the two-pair shuffle. -/
theorem raw_outer :
    raw A D R S ≫ TopPair.singularChainComplexMap (totalToOuter.app (triple A h)) (R ⊗ S) =
      (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
        (TopPair.ofSubset B).singularChainComplexπ S) ≫ shuffle A B R S := by
  rw [id_tensor_π_shuffle]
  unfold raw
  erw [Category.assoc, ← TopPair.singularChainComplexMap_comp, outer_square]
  rfl

/-- The morphism from `C(X, A) ⊗ (C(B) → C(Y) → C(Y, B))` to the chain
sequence of the product triple. -/
def sequenceMap :
    tensorLeftShortComplex ((TopPair.ofSubset A).singularChainComplex R)
      ((TopPair.ofSubset B).singularChainComplexShortComplex S) ⟶
    (triple A h).singularChainComplexShortComplex (R ⊗ S) :=
  ShortComplex.homMk
    (raw A (RelativeSuspension.subQ B D) R S ≫ TopPair.singularChainComplexMap
      (innerIncl A h) (R ⊗ S)) (raw A D R S) (shuffle A B R S)
    (raw_inner A R S h) (raw_outer A R S h)

end TopComb.RelativeProduct
