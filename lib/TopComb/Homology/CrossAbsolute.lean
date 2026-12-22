module

public import TopComb.Homology.CrossNaturality

/-!
# Products with lifts from absolute homology

If one factor lifts to absolute homology, one face alone represents the
boundary in the union. We first compare the cycle representatives.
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

variable {U V : C} {p q i j n : ℕ}

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
theorem projected_class (p : ℕ) (e : (chains X R).cycles p ⟶ (chains X R).X p)
    (he : e = (chains X R).iCycles p)
    (h : (0 : (chains X R).cycles p ⟶ (chains (TopCat.of A) R).X ((ComplexShape.down ℕ).next p)) ≫
      (push (TopPair.ofSubset A).map R).f _ = e ≫ (chains X R).d p _) :
    (chains X R).homologyπ p ≫ (TopPair.ofSubset A).singularHomologyπ R p =
      relativeClass A R rfl e 0 h := by
  subst e
  have hz : Represents (chains X R) ((chains X R).iCycles p) ((chains X R).homologyπ p) :=
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  exact (hz.map ((TopPair.ofSubset A).singularChainComplexπ R)).unique
    (relativeClass_represents A R rfl _ _ h)

theorem productChain_zero_left (i : ℕ) (b : V ⟶ (chains Y S).X q) (n : ℕ) :
    productChain X Y R S (0 : U ⟶ (chains X R).X i) b n = 0 := by
  unfold productChain tensorChain
  split <;> simp

theorem productChain_zero_right (j : ℕ) (a : U ⟶ (chains X R).X p) (n : ℕ) :
    productChain X Y R S a (0 : V ⟶ (chains Y S).X j) n = 0 := by
  unfold productChain tensorChain
  split <;> simp

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

/-- The absolute cross product on cycle representatives. -/
theorem absolute_represents (hn : p + q = n) {a : U ⟶ (chains X R).X p}
    {b : V ⟶ (chains Y S).X q} {x : U ⟶ (chains X R).homology p}
    {y : V ⟶ (chains Y S).homology q}
    (hx : Represents (chains X R) a x) (hy : Represents (chains Y S) b y) :
    Represents (chains (X ⊗ Y) (R ⊗ S)) (productChain X Y R S a b n)
      ((x ⊗ₘ y) ≫ TopCat.singularHomologyCross X Y R S p q n hn) := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  erw [TopCat.singularHomologyCross_def, ← tensorHom_comp_tensorHom, Category.assoc,
    homologyπ_tensorHom_homologyCross_assoc, homologyπ_naturality]
  refine ⟨(z ⊗ₘ t) ≫ cyclesCross _ _ p q n hn ≫ cyclesMap (TopCat.shuffle X Y R S) n, ?_,
    by erw [Category.assoc, Category.assoc]⟩
  erw [Category.assoc, Category.assoc, cyclesMap_i, cyclesCross_iCycles_assoc,
    tensorHom_comp_tensorHom_assoc, hz, ht, ← Category.assoc, productChain, tensorChain,
    dite_eq_left hn]

variable {p q i j n : ℕ}
  (hi : (ComplexShape.down ℕ).next p = i) (hj : (ComplexShape.down ℕ).next q = j)
  (hn : p + q = n + 1) (a : U ⟶ (chains X R).X p) (a' : U ⟶ (chains (TopCat.of A) R).X i)
  (b : V ⟶ (chains Y S).X q) (b' : V ⟶ (chains (TopCat.of B) S).X j)
  (ha : a' ≫ (push (TopPair.ofSubset A).map R).f i = a ≫ (chains X R).d p i)
  (hb : b' ≫ (push (TopPair.ofSubset B).map S).f j = b ≫ (chains Y S).d q j)

include hn in
theorem boundary_represents :
    Represents (chains (pair A B).snd (R ⊗ S))
      (boundaryChain A B R S a a' b b' n)
      ((relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
        cross A B R S p q (n + 1) hn ≫ (pair A B).singularHomologyδ (R ⊗ S) (n + 1) n rfl) :=
  ⟨_, HomologicalComplex.liftCycles_i _ _ _ rfl (pair_boundary_cycle (R ⊗ S) (pair A B) n _ _
    (boundaryChain_inclusion A B R S hi hj hn a a' b b' ha hb)),
    (cross_lifts_boundary A B R S hi hj hn a a' b b' ha hb).symm⟩

end TopComb.RelativeProduct
