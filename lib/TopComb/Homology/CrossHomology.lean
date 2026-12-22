module

public import TopComb.Homology.CrossTriple

/-!
# The relative cross product and the signed boundary of a triple

The two-pair shuffle gives an external homology product. Naturality of
connecting morphisms and the algebraic sign rule for tensor products give
the boundary formula of tom Dieck II(3.7), with arbitrary first factor.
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

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

/-- The external product on the singular homology of two pairs. -/
def cross (p q n : ℕ) (hn : p + q = n) :
    (TopPair.ofSubset A).singularHomology R p ⊗ (TopPair.ofSubset B).singularHomology S q ⟶
      (pair A B).singularHomology (R ⊗ S) n :=
  homologyCross ((TopPair.ofSubset A).singularChainComplex R)
    ((TopPair.ofSubset B).singularChainComplex S) p q n hn ≫
      homologyMap (shuffle A B R S) n

/-- Passing to relative homology in the second factor commutes with the product. -/
theorem cross_projection (p q n : ℕ) (hn : p + q = n) :
    ((TopPair.ofSubset A).singularHomology R p ◁ (TopPair.ofSubset B).singularHomologyπ S q) ≫
      cross A B R S p q n hn =
    homologyCross ((TopPair.ofSubset A).singularChainComplex R)
      ((TopCat.toSSet.obj Y).chainComplex S) p q n hn ≫ homologyMap (raw A B R S) n := by
  have h := homologyCross_naturality (L := (TopCat.toSSet.obj Y).chainComplex S)
    (𝟙 ((TopPair.ofSubset A).singularChainComplex R)) ((TopPair.ofSubset B).singularChainComplexπ S)
      p q n hn
  rw [homologyMap_id, id_tensorHom] at h
  unfold cross
  erw [← Category.assoc, h, Category.assoc, ← homologyMap_comp, id_tensor_π_shuffle]
  rfl

/-- On two absolute classes the product is the image of the ordinary shuffle product. -/
theorem cross_projections (p q n : ℕ) (hn : p + q = n) :
    ((TopPair.ofSubset A).singularHomologyπ R p ⊗ₘ (TopPair.ofSubset B).singularHomologyπ S q) ≫
      cross A B R S p q n hn =
    TopCat.singularHomologyCross X Y R S p q n hn ≫ (pair A B).singularHomologyπ (R ⊗ S) n := by
  have h := TopCat.singularHomologyCross_comp_singularHomologyπ X Y A R S p q n hn
  have hπ := TopPair.singularHomologyπ_naturality (leftIncl A B) (R ⊗ S) n
  have he : TopPair.Hom.fst (leftIncl A B) = 𝟙 (X ⊗ Y) := TopPair.ofSubsetMap_fst _ _
  erw [he, CategoryTheory.Functor.map_id, SSet.homologyMap_id, Category.id_comp] at hπ
  erw [tensorHom_def, Category.assoc, cross_projection, hπ, ← Category.assoc _ _
    (TopPair.singularHomologyMap (leftIncl A B) (R ⊗ S) n), h]
  unfold raw
  erw [homologyMap_comp, Category.assoc, TopCat.singularHomologyCrossRel_def, Category.assoc]
  rfl

variable {B} {D : Set Y} (h : D ⊆ B)

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)] in
/-- The connecting map on the second pair followed by projection to `H(B, D)`. -/
theorem inner_projection (q : ℕ) :
    (RelativeSuspension.innerTriple h).singularHomologyδ S (q + 1) q rfl ≫
      TopPair.singularHomologyMap (RelativeSuspension.innerIso h) S q =
    (TopPair.ofSubset B).singularHomologyδ S (q + 1) q rfl ≫
      (TopPair.ofSubset (RelativeSuspension.subQ B D)).singularHomologyπ S q := by
  erw [singularHomologyδ_eq_comp_singularHomologyπ _ _ (q + 1) q rfl, Category.assoc,
    ← TopPair.singularHomologyπ_naturality]
  have he : TopPair.Hom.fst (RelativeSuspension.innerIso h) = 𝟙 (TopCat.of B) := rfl
  erw [he, CategoryTheory.Functor.map_id, SSet.homologyMap_id, Category.id_comp]
  rfl

variable [∀ T : C, (tensorLeft T).PreservesEpimorphisms]

/-- The signed boundary formula with the second boundary still absolute. -/
theorem cross_boundary_raw (p q : ℕ) :
    cross A B R S p (q + 1) (p + q + 1) rfl ≫
        (triple A h).singularHomologyδ (R ⊗ S) (p + q + 1) (p + q) rfl =
      (-1 : ℤ)^p • (((TopPair.ofSubset A).singularHomology R p ◁
        (TopPair.ofSubset B).singularHomologyδ S (q + 1) q rfl) ≫
        homologyCross ((TopPair.ofSubset A).singularChainComplex R)
          ((TopCat.toSSet.obj (TopCat.of B)).chainComplex S) p q (p + q) rfl ≫
        homologyMap (raw A (RelativeSuspension.subQ B D) R S ≫
          TopPair.singularChainComplexMap (innerIncl A h) (R ⊗ S)) (p + q)) := by
  have hn := HomologySequence.δ_naturality (sequenceMap A R S h) (shortExact A B R S)
    ((triple A h).shortExact_singularChainComplexShortComplex (R ⊗ S)) (p + q + 1) (p + q) rfl
  have hδ := homologyCross_comp_δ ((TopPair.ofSubset A).singularChainComplex R)
    ((TopPair.ofSubset B).shortExact_singularChainComplexShortComplex S)
    (shortExact A B R S) (p := p) (q := q + 1) (q' := q) rfl (n := p + q + 1)
    (n' := p + q) rfl rfl
  rw [ComplexShape.ε_down_ℕ, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hδ
  unfold cross
  erw [singularHomologyδ_def _ _ (p + q + 1) (p + q) rfl, Category.assoc, ← hn, ← Category.assoc, hδ,
    Preadditive.zsmul_comp, Category.assoc]
  rfl

/-- **tom Dieck II(3.7).** Multiplication by a class of degree `p` commutes with
the connecting morphism of any triple up to `(-1)^p` and the canonical inclusion. -/
theorem cross_boundary (p q : ℕ) :
    cross A B R S p (q + 1) (p + q + 1) rfl ≫
        (triple A h).singularHomologyδ (R ⊗ S) (p + q + 1) (p + q) rfl =
      (-1 : ℤ)^p • (((TopPair.ofSubset A).singularHomology R p ◁
        ((RelativeSuspension.innerTriple h).singularHomologyδ S (q + 1) q rfl ≫
          TopPair.singularHomologyMap (RelativeSuspension.innerIso h) S q)) ≫
        cross A (RelativeSuspension.subQ B D) R S p q (p + q) rfl ≫
          TopPair.singularHomologyMap (innerIncl A h) (R ⊗ S) (p + q)) := by
  rw [cross_boundary_raw, inner_projection]
  erw [whiskerLeft_comp_assoc _ ((TopPair.ofSubset B).singularHomologyδ S (q + 1) q rfl)
    ((TopPair.ofSubset (RelativeSuspension.subQ B D)).singularHomologyπ S q)]
  erw [← Category.assoc _ (cross _ _ _ _ _ _ _ _), cross_projection,
    homologyMap_comp, Category.assoc]
  rfl

end TopComb.RelativeProduct
