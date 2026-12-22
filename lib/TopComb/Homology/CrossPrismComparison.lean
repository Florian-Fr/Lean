module

public import TopComb.Homology.CrossPrismBoundary

/-!
# External product with the interval generator equals prism suspension

The connecting map modulo the bottom and sides is an isomorphism. Both
constructions followed by this isomorphism give the inclusion of the top
face. This argument compares the maps on homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TopComb.RelativeProduct TauCeti TauCeti.TopTriple unitInterval Simplicial

universe v u

namespace TopComb.PrismProduct

open RelativeProduct



attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [HasCoproducts.{0} C] {X Y : TopCat.{0}} (S : C)

omit [MonoidalCategory C] [HasCoproducts.{0} C] in
theorem precompose {K : ChainComplex C ℕ} {p : ℕ} {U V : C}
    {a : U ⟶ K.X p} {x : U ⟶ K.homology p} (h : Represents K a x) (f : V ⟶ U) :
    Represents K (f ≫ a) (f ≫ x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨f ≫ z, Category.assoc _ _ _, Category.assoc _ _ _⟩

variable (Q : Set Y) [MonoidalPreadditive C]
variable [∀ (T : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {U : C} {p : ℕ}
variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

/-- External multiplication by the class of the identity path, with the unit
coefficient identified using the left unitor. -/
def intervalProduct (p : ℕ) :
    (TopPair.ofSubset Q).singularHomology S p ⟶
      (RelativeSuspension.pair Q).singularHomology S (p + 1) :=
  (λ_ ((TopPair.ofSubset Q).singularHomology S p)).inv ≫
    (generator C ⊗ₘ 𝟙 ((TopPair.ofSubset Q).singularHomology S p)) ≫
      cross ends Q (𝟙_ C) S 1 p (p + 1) (by omega) ≫
        TopPair.singularHomologyMap (bridge Q) (𝟙_ C ⊗ S) (p + 1) ≫
          homologyMap (normalizePair S (RelativeSuspension.pair Q)) (p + 1)

/-- Evaluation of the product boundary on a lifted relative cycle. -/
theorem generator_boundary {j : ℕ} (hj : (ComplexShape.down ℕ).next p = j)
    (b : U ⟶ (chains Y S).X p) (b' : U ⟶ (chains (TopCat.of Q) S).X j)
    (hb : b' ≫ (push (TopPair.ofSubset Q).map S).f j = b ≫ (chains Y S).d p j) :
    (generator C ⊗ₘ relativeClass Q S hj b b' hb) ≫
      cross ends Q (𝟙_ C) S 1 p (p + 1) (by omega) ≫
        (pair ends Q).singularHomologyδ (𝟙_ C ⊗ S) (p + 1) p rfl ≫ homologyMap (reduce S Q) p =
      (λ_ U).hom ≫ relativeClass Q S hj b b' hb ≫
        TopPair.singularHomologyMap (RelativeSuspension.topInner Q) S p := by
  have h := (boundary_represents ends Q (𝟙_ C) S (ChainComplex.next_nat_succ 0) hj
    (show 1 + p = p + 1 by omega) (edge C) (edgeBoundary C) b b' (edge_d C) hb).map (reduce S Q)
  erw [reduce_boundary, Category.assoc (_ ⊗ₘ _), Category.assoc (cross _ _ _ _ _ _ _ _)] at h
  have ht := precompose ((relativeClass_represents Q S hj b b' hb).map
    (TopPair.singularChainComplexMap (RelativeSuspension.topInner Q) S)) (λ_ U).hom
  exact h.unique ht

/-- **The prism identity in homology.** The external product with the oriented
interval class is the prism suspension for every pair. -/
theorem intervalProduct_eq_suspension (p : ℕ) :
    intervalProduct S Q p = RelativeSuspension.suspension Q S p := by
  obtain ⟨U, b, b', hb, he⟩ := exists_epi_relativeClass Q S (p := p) rfl
  let x := relativeClass Q S rfl b b' hb
  apply (cancel_mono ((RelativeSuspension.triple Q).singularHomologyδ S (p + 1) p rfl)).mp
  apply (cancel_epi x).mp
  erw [RelativeSuspension.suspension_triple_δ Q S p, intervalProduct, Category.assoc (λ_ _).inv,
    Category.assoc (generator C ⊗ₘ _), Category.assoc (cross _ _ _ _ _ _ _ _),
    Category.assoc (TopPair.singularHomologyMap (bridge Q) _ _)]
  erw [bridge_δ S Q p, leftUnitor_inv_naturality_assoc x,
    whiskerLeft_comp_tensorHom_assoc, Category.comp_id]
  unfold x
  erw [generator_boundary, Iso.inv_hom_id_assoc]

end TopComb.PrismProduct
