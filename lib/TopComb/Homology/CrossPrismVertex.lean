module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TopComb.Homology.CrossOneFace

/-!
# Multiplication by a vertex

Shuffling with a vertex is the inclusion of a slice, with the coefficient
unit removed by the left unitor.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TopComb.RelativeProduct TauCeti TauCeti.TopTriple unitInterval Simplicial

universe v u

namespace TopComb.PrismProduct

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{0} C] {X Y : TopCat.{0}} (S : C)

/-- The coefficient change from `𝟙 ⊗ S` to `S`. -/
abbrev normalize (Y : TopCat.{0}) :
    chains Y (𝟙_ C ⊗ S) ⟶ chains Y S :=
  ((SSet.chainComplexFunctor C).map (λ_ S).hom).app (TopCat.toSSet.obj Y)

omit [MonoidalPreadditive C] in
theorem normalize_map (g : X ⟶ Y) :
    push g (𝟙_ C ⊗ S) ≫ normalize S Y = normalize S X ≫ push g S :=
  ((SSet.chainComplexFunctor C).map (λ_ S).hom).naturality (TopCat.toSSet.map g)

variable (C) in
/-- A vertex with coefficients in the monoidal unit. -/
def vertex (X : TopCat.{0}) (x : X) : 𝟙_ C ⟶ (chains X (𝟙_ C)).X 0 :=
  (TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)

variable (C) in
omit [MonoidalPreadditive C] in
theorem vertex_map (f : X ⟶ Y) (x : X) :
    vertex C X x ≫ (push f (𝟙_ C)).f 0 = vertex C Y (f x) := by
  unfold vertex push
  rw [SSet.ι_chainComplexMap_f, TopCat.toSSet_map_app_toSSetObj₀Equiv_symm]

variable [∀ (T : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {U : C} {p : ℕ}

theorem vertex_snd_id (x : X) (Y : TopCat.{0}) (p : ℕ) :
    productChain X Y (𝟙_ C) S (vertex C X x) (𝟙 ((chains Y S).X p)) p ≫
      (push (snd X Y) (𝟙_ C ⊗ S)).f p ≫ (normalize S Y).f p = (λ_ ((chains Y S).X p)).hom := by
  apply (cancel_epi (λ_ ((chains Y S).X p)).inv).mp
  refine SSet.chainComplex_hom_ext fun y ↦ ?_
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc]
  unfold productChain tensorChain vertex
  rw [dite_eq_left (zero_add p), Category.assoc, Category.assoc,
    whiskerLeft_comp_tensorHom_assoc, Category.comp_id]
  erw [TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_snd_assoc,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

theorem vertex_snd (x : X) (a : U ⟶ (chains Y S).X p) :
    productChain X Y (𝟙_ C) S (vertex C X x) a p ≫
      (push (snd X Y) (𝟙_ C ⊗ S)).f p ≫ (normalize S Y).f p = (λ_ U).hom ≫ a := by
  rw [← leftUnitor_naturality, ← vertex_snd_id S x Y]
  unfold productChain tensorChain
  rw [dite_eq_left (zero_add p), dite_eq_left (zero_add p)]
  simp only [Category.assoc, whiskerLeft_comp_tensorHom_assoc, Category.comp_id]

/-- Multiplication by the vertex at `x` inserts `x` as the first coordinate. -/
theorem vertex_product (x : X) (a : U ⟶ (chains Y S).X p) {Z : TopCat.{0}}
    (g : X ⊗ Y ⟶ Z) (t : Y ⟶ Z) (ht : ∀ y, g (x, y) = t y) :
    productChain X Y (𝟙_ C) S (vertex C X x) a p ≫ (push g (𝟙_ C ⊗ S)).f p ≫
      (normalize S Z).f p = (λ_ U).hom ≫ a ≫ (push t S).f p := by
  let P := TopCat.of Unit
  let f : P ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
  have he : (f ⊗ₘ 𝟙 Y) ≫ g = snd P Y ≫ t := by
    exact TopCat.ext fun z ↦ ht z.2
  have h := productChain_map (𝟙_ C) S f (𝟙 Y) (vertex C P ()) a p
  rw [vertex_map, push_id, HomologicalComplex.id_f, Category.comp_id] at h
  change _ = productChain X Y (𝟙_ C) S (vertex C X x) a p at h
  rw [← h, Category.assoc, ← HomologicalComplex.comp_f_assoc, push_comp, he, ← push_comp,
    HomologicalComplex.comp_f, Category.assoc, ← HomologicalComplex.comp_f,
    normalize_map, HomologicalComplex.comp_f]
  exact (Category.assoc _ _ _).symm.trans <| ((Category.assoc _ _ _).symm.trans
    (((Category.assoc _ _ _).trans (vertex_snd S (X := P) () a)) =≫ _)).trans
    (Category.assoc _ _ _)

end TopComb.PrismProduct
