module

public import TopComb.Homology.CrossRepresentatives

/-!
# Face products modulo the intersection

After passing to homology of the union relative to the corner `A × B`,
the two terms of the boundary formula give separate homology classes.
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

variable {U V : C} {p q : ℕ}

/-- The degree-`n` component of the external product. -/
def crossAt (p q n : ℕ) :
    (TopPair.ofSubset A).singularHomology R p ⊗ (TopPair.ofSubset B).singularHomology S q ⟶
      (pair A B).singularHomology (R ⊗ S) n :=
  if h : p + q = n then cross A B R S p q n h else 0

theorem crossAt_represents (n : ℕ) {a : U ⟶ (chains X R).X p} {b : V ⟶ (chains Y S).X q}
    {x : U ⟶ (TopPair.ofSubset A).singularHomology R p}
    {y : V ⟶ (TopPair.ofSubset B).singularHomology S q}
    (hx : Represents ((TopPair.ofSubset A).singularChainComplex R)
      (a ≫ ((TopPair.ofSubset A).singularChainComplexπ R).f p) x)
    (hy : Represents ((TopPair.ofSubset B).singularChainComplex S)
      (b ≫ ((TopPair.ofSubset B).singularChainComplexπ S).f q) y) :
    Represents ((pair A B).singularChainComplex (R ⊗ S))
      (productChain X Y R S a b n ≫ ((pair A B).singularChainComplexπ (R ⊗ S)).f n)
      ((x ⊗ₘ y) ≫ crossAt A B R S p q n) := by
  by_cases hn : p + q = n
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    rw [crossAt, dite_eq_left hn, cross, ← tensorHom_comp_tensorHom, Category.assoc,
      homologyπ_tensorHom_homologyCross_assoc, homologyπ_naturality]
    refine ⟨(z ⊗ₘ t) ≫ cyclesCross _ _ p q n hn ≫ cyclesMap (shuffle A B R S) n, ?_,
      by rw [Category.assoc, Category.assoc]⟩
    erw [Category.assoc, Category.assoc, cyclesMap_i, cyclesCross_iCycles_assoc,
      tensorHom_comp_tensorHom_assoc, hz, ht, ← Category.assoc]
    simpa only [tensorChain, dite_eq_left hn] using shuffle_lifts A B R S (n := n) a b
  · erw [crossAt, dite_eq_right hn, comp_zero, productChain, tensorChain, dite_eq_right hn,
      zero_comp, zero_comp]
    exact Represents.zero

theorem map_crossAt_represents {P : TopPair.{w}} (f : pair A B ⟶ P) (n : ℕ)
    {a : U ⟶ (chains X R).X p} {b : V ⟶ (chains Y S).X q}
    {x : U ⟶ (TopPair.ofSubset A).singularHomology R p}
    {y : V ⟶ (TopPair.ofSubset B).singularHomology S q}
    (hx : Represents ((TopPair.ofSubset A).singularChainComplex R)
      (a ≫ ((TopPair.ofSubset A).singularChainComplexπ R).f p) x)
    (hy : Represents ((TopPair.ofSubset B).singularChainComplex S)
      (b ≫ ((TopPair.ofSubset B).singularChainComplexπ S).f q) y) :
    Represents (P.singularChainComplex (R ⊗ S))
      ((productChain X Y R S a b n ≫ (push (TopPair.Hom.fst f) (R ⊗ S)).f n) ≫
        (P.singularChainComplexπ (R ⊗ S)).f n)
      ((x ⊗ₘ y) ≫ crossAt A B R S p q n ≫ TopPair.singularHomologyMap f (R ⊗ S) n) := by
  have hr := (crossAt_represents A B R S n hx hy).map
    (TopPair.singularChainComplexMap f (R ⊗ S))
  erw [Category.assoc, ← HomologicalComplex.comp_f, ← TopPair.singularChainComplexπ_pair_naturality,
    HomologicalComplex.comp_f, ← Category.assoc, Category.assoc (x ⊗ₘ y)] at hr
  exact hr

/-- The corner `A × B ⊆ X × Y`. -/
def corner : Set (TopCat.of (X × Y)) := {z | z.1 ∈ A ∧ z.2 ∈ B}

/-- The triple `(X × Y, A × Y ∪ X × B, A × B)`. -/
abbrev cornerTriple : TopTriple.{w} := TopTriple.ofSubset
  (show corner A B ⊆ base A B from fun _ h ↦ Or.inl h.1)

/-- Inclusion of the left face, relative to the corner. -/
def leftFaceMap :
    pair (∅ : Set (TopCat.of A)) B ⟶ innerPair.obj (cornerTriple A B) :=
  TopPair.ofHom (leftFace A B)
    (TopCat.ofHom ⟨fun z ↦ ⟨(z.1.1.1, z.1.2), z.1.1.2, z.2.elim False.elim id⟩,
      by fun_prop⟩) rfl

/-- Inclusion of the right face, relative to the corner. -/
def rightFaceMap :
    pair A (∅ : Set (TopCat.of B)) ⟶ innerPair.obj (cornerTriple A B) :=
  TopPair.ofHom (rightFace A B)
    (TopCat.ofHom ⟨fun z ↦ ⟨(z.1.1, z.1.2.1), z.2.elim id False.elim, z.1.2.2⟩,
      by fun_prop⟩) rfl

/-- The product `∂x × y` included from the left face. -/
def leftTerm (p q i n : ℕ) :
    (TopPair.ofSubset A).singularHomology R p ⊗ (TopPair.ofSubset B).singularHomology S q ⟶
      (innerPair.obj (cornerTriple A B)).singularHomology (R ⊗ S) n :=
  ((connecting A R p i ≫ (TopPair.ofSubset (∅ : Set (TopCat.of A))).singularHomologyπ R i) ⊗ₘ
    𝟙 ((TopPair.ofSubset B).singularHomology S q)) ≫
      crossAt (∅ : Set (TopCat.of A)) B R S i q n ≫
        TopPair.singularHomologyMap (leftFaceMap A B) (R ⊗ S) n

/-- The product `x × ∂y` included from the right face, before inserting its sign. -/
def rightTerm (p q j n : ℕ) :
    (TopPair.ofSubset A).singularHomology R p ⊗ (TopPair.ofSubset B).singularHomology S q ⟶
      (innerPair.obj (cornerTriple A B)).singularHomology (R ⊗ S) n :=
  (𝟙 ((TopPair.ofSubset A).singularHomology R p) ⊗ₘ
    (connecting B S q j ≫ (TopPair.ofSubset (∅ : Set (TopCat.of B))).singularHomologyπ S j)) ≫
      crossAt A (∅ : Set (TopCat.of B)) R S p j n ≫
        TopPair.singularHomologyMap (rightFaceMap A B) (R ⊗ S) n

end TopComb.RelativeProduct
