module

public import TopComb.Homology.CrossLeibniz

/-!
# Naturality of the relative product

Maps of both pairs preserve the external product. The result follows from
the naturality of the absolute shuffle on representatives.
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

variable {U : C} {p : ℕ} {X' Y' : TopCat.{w}} {A' : Set X'} {B' : Set Y'}
  (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B')

/-- The product map of two maps of pairs. -/
def pairMap : pair A B ⟶ pair A' B' :=
  TopPair.ofSubsetMap (f ⊗ₘ g) fun _ h ↦ h.imp (@hf _) (@hg _)

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
theorem map_represents {P Q : TopPair.{w}} (φ : P ⟶ Q) {a : U ⟶ (chains P.fst R).X p}
    {x : U ⟶ P.singularHomology R p}
    (hx : Represents (P.singularChainComplex R) (a ≫ (P.singularChainComplexπ R).f p) x) :
    Represents (Q.singularChainComplex R)
      ((a ≫ (push (TopPair.Hom.fst φ) R).f p) ≫ (Q.singularChainComplexπ R).f p)
      (x ≫ TopPair.singularHomologyMap φ R p) := by
  have h := hx.map (TopPair.singularChainComplexMap φ R)
  erw [Category.assoc, ← HomologicalComplex.comp_f, ← TopPair.singularChainComplexπ_pair_naturality,
    HomologicalComplex.comp_f, ← Category.assoc] at h
  exact h

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  [∀ T : C, (tensorLeft T).PreservesEpimorphisms]
  [∀ T : C, (tensorRight T).PreservesEpimorphisms]

/-- The relative cross product is natural in both pairs. -/
theorem cross_naturality (p q n : ℕ) (hn : p + q = n) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) R p ⊗ₘ
      TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) S q) ≫
        cross A' B' R S p q n hn =
      cross A B R S p q n hn ≫
        TopPair.singularHomologyMap (pairMap A B f hf g hg) (R ⊗ S) n := by
  obtain ⟨U, a, a', ha, h₁⟩ := exists_epi_relativeClass A R (p := p) rfl
  obtain ⟨V, b, b', hb, h₂⟩ := exists_epi_relativeClass B S (p := q) rfl
  have he : Epi (relativeClass A R rfl a a' ha ⊗ₘ relativeClass B S rfl b b' hb) := by
    rw [tensorHom_def]
    exact epi_comp ((tensorRight V).map (relativeClass A R rfl a a' ha))
      ((tensorLeft _).map (relativeClass B S rfl b b' hb))
  apply (cancel_epi (relativeClass A R rfl a a' ha ⊗ₘ relativeClass B S rfl b b' hb)).mp
  rw [tensorHom_comp_tensorHom_assoc]
  have hx := relativeClass_represents A R rfl a a' ha
  have hy := relativeClass_represents B S rfl b b' hb
  have hx' := map_represents R (TopPair.ofSubsetMap f hf) hx
  have hy' := map_represents S (TopPair.ofSubsetMap g hg) hy
  erw [TopPair.ofSubsetMap_fst] at hx' hy'
  have hl := crossAt_represents A' B' R S n hx' hy'
  have hr := map_crossAt_represents A B R S (pairMap A B f hf g hg) n hx hy
  have hm : TopPair.Hom.fst (pairMap A B f hf g hg) = f ⊗ₘ g := TopPair.ofSubsetMap_fst _ _
  erw [hm, productChain_map] at hr
  rw [crossAt, dite_eq_left hn] at hl hr
  exact hl.unique hr

end TopComb.RelativeProduct
