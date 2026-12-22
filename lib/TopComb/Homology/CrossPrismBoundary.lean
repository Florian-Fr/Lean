module

public import TopComb.Homology.CrossPrismInterval

/-!
# The product boundary modulo the bottom and sides

Projection to the inner pair of the suspension triple kills the bottom
and sides of the prism. The top face is multiplication by a vertex.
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

variable (Q : Set Y)

theorem right_zero :
    push (rightFace ends Q) (𝟙_ C ⊗ S) ≫ reduce S Q = 0 := by
  let T := innerPair.obj (RelativeSuspension.triple Q)
  let g : segment ⊗ TopCat.of Q ⟶ T.snd :=
    TopCat.ofHom ⟨fun z ↦ ⟨(z.1, z.2.1), Or.inr z.2.2⟩, by fun_prop⟩
  have h : rightFace ends Q ≫ bridgeBase Q = g ≫ T.map := rfl
  have hz : push T.map S ≫ T.singularChainComplexπ S = 0 :=
    TopPair.chainComplexMap_comp_singularChainComplexπ T S
  unfold reduce
  erw [← Category.assoc, push_comp, h, ← Category.assoc, normalize_map,
    ← push_comp, Category.assoc, Category.assoc, hz, comp_zero, comp_zero]

variable [MonoidalPreadditive C]
variable [∀ (T : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {U : C} {p : ℕ}

theorem left_product (x : TopCat.of ends) (b : U ⟶ (chains Y S).X p)
    (t : Y ⟶ (RelativeSuspension.pair Q).snd)
    (ht : ∀ y, (leftFace ends Q ≫ bridgeBase Q) (x,y) = t y) :
    (productChain (TopCat.of ends) Y (𝟙_ C) S (vertex C _ x) b p ≫
      (push (leftFace ends Q) (𝟙_ C ⊗ S)).f p) ≫ (reduce S Q).f p =
      (λ_ U).hom ≫ b ≫ (push t S).f p ≫
        ((innerPair.obj (RelativeSuspension.triple Q)).singularChainComplexπ S).f p := by
  have hv := vertex_product S x b (leftFace ends Q ≫ bridgeBase Q) t ht
  rw [← push_comp, HomologicalComplex.comp_f, Category.assoc] at hv
  unfold reduce
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc]
  exact (reassoc_of% hv) _

theorem vertex_difference (b : U ⟶ (chains Y S).X p) :
    productChain (TopCat.of ends) Y (𝟙_ C) S (edgeBoundary C) b p =
      productChain (TopCat.of ends) Y (𝟙_ C) S (vertex C _ topEnd) b p -
        productChain (TopCat.of ends) Y (𝟙_ C) S (vertex C _ botEnd) b p := by
  have h : (edgeBoundary C ⊗ₘ b) = (vertex C _ topEnd ⊗ₘ b) - (vertex C _ botEnd ⊗ₘ b) := by
    rw [tensorHom_def, tensorHom_def, tensorHom_def, edgeBoundary]
    have e : (vertex C _ topEnd - vertex C _ botEnd) ▷ U =
        vertex C _ topEnd ▷ U - vertex C _ botEnd ▷ U :=
      (tensorRight U).map_sub
    rw [e, Preadditive.sub_comp]
  simp only [productChain, tensorChain, dite_eq_left (zero_add p), h, Preadditive.sub_comp]

theorem reduce_boundary {j : ℕ} (b : U ⟶ (chains Y S).X p)
    (b' : U ⟶ (chains (TopCat.of Q) S).X j) :
    boundaryChain ends Q (𝟙_ C) S (edge C) (edgeBoundary C) b b' p ≫ (reduce S Q).f p =
      (λ_ U).hom ≫ (b ≫ ((TopPair.ofSubset Q).singularChainComplexπ S).f p) ≫
        (TopPair.singularChainComplexMap (RelativeSuspension.topInner Q) S).f p := by
  have ht := left_product S Q topEnd b (RelativeSuspension.topBase Q) (fun _ ↦ rfl)
  have hb := left_product S Q botEnd b (RelativeSuspension.botBase Q) (fun _ ↦ rfl)
  have hz : push (RelativeSuspension.botBase Q) S ≫
      (innerPair.obj (RelativeSuspension.triple Q)).singularChainComplexπ S = 0 :=
    RelativeSuspension.botChain_π_inner Q S
  have he : push (RelativeSuspension.topBase Q) S ≫
      (innerPair.obj (RelativeSuspension.triple Q)).singularChainComplexπ S =
      (TopPair.ofSubset Q).singularChainComplexπ S ≫
        TopPair.singularChainComplexMap (RelativeSuspension.topInner Q) S :=
    TopPair.singularChainComplexπ_pair_naturality (RelativeSuspension.topInner Q) S
  have hright := HomologicalComplex.congr_hom (right_zero S Q) p
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hright
  have hh := HomologicalComplex.congr_hom he p
  have hz' := HomologicalComplex.congr_hom hz p
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hh
  erw [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hz'
  rw [boundaryChain, Preadditive.add_comp, Preadditive.zsmul_comp]
  rw [Category.assoc _ ((push (rightFace ends Q) (𝟙_ C ⊗ S)).f p),
    hright, comp_zero, smul_zero, add_zero]
  erw [vertex_difference, Preadditive.sub_comp, Preadditive.sub_comp, ht, hb, hh, hz',
    comp_zero, comp_zero, sub_zero]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

end TopComb.PrismProduct
