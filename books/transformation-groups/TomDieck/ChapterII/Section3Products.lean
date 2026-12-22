module

public import TopComb.Homology.CrossOneFace

/-!
# Chapter II, Section 3. External products and connecting maps

T. tom Dieck, *Transformation Groups*, pp. 113–114. For subsets `A ⊆ X` and
`B ⊆ Y`, let `D = A × Y ∪ X × B` and `E = A × B`. The relative shuffle
defines an external product with values in `H(X × Y, D)`. The coefficients
of the product are `R ⊗ S`, with tensor products taken in an abelian
monoidal category, for example modules over a commutative ring.

* (3.6) The boundary in `H(D)` is represented by the sum of two face
  products. In `H(D, E)` the two terms give separate classes. If one input
  comes from absolute homology, a single face gives the answer in `H(D)`.
* (3.7) For `F ⊆ B`, project the boundary modulo `A × Y ∪ X × F`.
  The resulting connecting morphism commutes with multiplication by a
  class of degree `p` up to the sign `(-1)^p`.

The prism construction of suspension in `Section3Suspension` is separate.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TopComb TopComb.RelativeProduct

universe w v u

namespace TomDieck

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {X Y : TopCat.{w}} (A : Set X) (B : Set Y)
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (R S : C)

section Representatives

variable {U V : C}
variable {p q i j n : ℕ}
  (hi : (ComplexShape.down ℕ).next p = i) (hj : (ComplexShape.down ℕ).next q = j)
  (hn : p + q = n + 1) (a : U ⟶ (chains X R).X p) (a' : U ⟶ (chains (TopCat.of A) R).X i)
  (b : V ⟶ (chains Y S).X q) (b' : V ⟶ (chains (TopCat.of B) S).X j)
  (ha : a' ≫ (push (TopPair.ofSubset A).map R).f i = a ≫ (chains X R).d p i)
  (hb : b' ≫ (push (TopPair.ofSubset B).map S).f j = b ≫ (chains Y S).d q j)

include hi hj hn ha hb in
/-- **Display II(3.6), on chains** (p. 113). For lifted relative cycles of
degrees `p` and `q`, the boundary of the shuffle is the inclusion of the sum
`∂a × b + (-1)^p a × ∂b` from `A × Y ∪ X × B`. -/
theorem display_II_3_6_chains :
    boundaryChain A B R S a a' b b' n ≫ (push (pair A B).map (R ⊗ S)).f n =
      productChain X Y R S a b (n + 1) ≫ (chains (X ⊗ Y) (R ⊗ S)).d (n + 1) n :=
  boundaryChain_inclusion A B R S hi hj hn a a' b b' ha hb

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

include hn in
/-- **Display II(3.6), the absolute boundary** (p. 113). The connecting
map sends the product of the two classes to the class of the signed sum of
the two face products in `Hₙ(A × Y ∪ X × B)`. -/
theorem display_II_3_6_boundary :
    (relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
      cross A B R S p q (n + 1) hn ≫ (pair A B).singularHomologyδ (R ⊗ S) (n + 1) n rfl =
    (chains (pair A B).snd (R ⊗ S)).liftCycles (boundaryChain A B R S a a' b b' n) _ rfl
        (pair_boundary_cycle (R ⊗ S) (pair A B) n _ _
          (boundaryChain_inclusion A B R S hi hj hn a a' b b' ha hb)) ≫
      (chains (pair A B).snd (R ⊗ S)).homologyπ n :=
  cross_lifts_boundary A B R S hi hj hn a a' b b' ha hb

end Representatives

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

/-- **Display II(3.6), external product of pairs** (p. 113). Projecting
both input classes to relative homology gives the projection of their
ordinary external product to the product pair. -/
theorem display_II_3_6_projection (p q n : ℕ) (h : p + q = n) :
    ((TopPair.ofSubset A).singularHomologyπ R p ⊗ₘ (TopPair.ofSubset B).singularHomologyπ S q) ≫
        cross A B R S p q n h =
      TopCat.singularHomologyCross X Y R S p q n h ≫ (pair A B).singularHomologyπ (R ⊗ S) n :=
  cross_projections A B R S p q n h

-- Preservation of cokernels gives the epimorphism hypotheses of the
-- representative and connecting-map arguments.
attribute [local instance 1100] NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels

/-- **Display II(3.6), naturality** (p. 113). Maps of pairs in either
factor commute with the external product. -/
theorem display_II_3_6_naturality {X' Y' : TopCat.{w}} {A' : Set X'} {B' : Set Y'}
    (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B')
    (p q n : ℕ) (h : p + q = n) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) R p ⊗ₘ
      TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) S q) ≫
        cross A' B' R S p q n h =
      cross A B R S p q n h ≫
        TopPair.singularHomologyMap (pairMap A B f hf g hg) (R ⊗ S) n :=
  cross_naturality A B R S f hf g hg p q n h

/-- **Display II(3.6), the product boundary diagram** (p. 113). With
`D = A × Y ∪ X × B` the connecting map to `Hₙ(D, A × B)` gives the sum
of `∂x × y` and `(-1)^p x × ∂y`, included from the two faces. In degree
zero the missing boundary term is zero. -/
theorem display_II_3_6_pairs {p q i j n : ℕ} (hi : (ComplexShape.down ℕ).next p = i)
    (hj : (ComplexShape.down ℕ).next q = j) (h : p + q = n + 1) :
    cross A B R S p q (n + 1) h ≫
        (cornerTriple A B).singularHomologyδ (R ⊗ S) (n + 1) n rfl =
      leftTerm A B R S p q i n + (-1 : ℤ)^p • rightTerm A B R S p q j n :=
  cross_leibniz A B R S hi hj h

/-- **Display II(3.6), second class absolute** (p. 113). In the homology
of the union the boundary is the inclusion of `∂x × y`. -/
theorem display_II_3_6_left (p q : ℕ) :
    (𝟙 ((TopPair.ofSubset A).singularHomology R (p + 1)) ⊗ₘ
      (TopPair.ofSubset B).singularHomologyπ S q) ≫
        cross A B R S (p + 1) q (p + q + 1) (by omega) ≫
          (pair A B).singularHomologyδ (R ⊗ S) (p + q + 1) (p + q) rfl =
    ((TopPair.ofSubset A).singularHomologyδ R (p + 1) p rfl ⊗ₘ 𝟙 ((chains Y S).homology q)) ≫
      TopCat.singularHomologyCross (TopCat.of A) Y R S p q (p + q) rfl ≫
        homologyMap (push (leftFace A B) (R ⊗ S)) (p + q) :=
  cross_boundary_first A B R S p q

/-- **Display II(3.6), first class absolute** (p. 113). In the homology
of the union the boundary is the inclusion of `(-1)^p x × ∂y`. -/
theorem display_II_3_6_right (p q : ℕ) :
    ((TopPair.ofSubset A).singularHomologyπ R p ⊗ₘ
      𝟙 ((TopPair.ofSubset B).singularHomology S (q + 1))) ≫
        cross A B R S p (q + 1) (p + q + 1) rfl ≫
          (pair A B).singularHomologyδ (R ⊗ S) (p + q + 1) (p + q) rfl =
    (-1 : ℤ)^p • ((𝟙 ((chains X R).homology p) ⊗ₘ
      (TopPair.ofSubset B).singularHomologyδ S (q + 1) q rfl) ≫
        TopCat.singularHomologyCross X (TopCat.of B) R S p q (p + q) rfl ≫
          homologyMap (push (rightFace A B) (R ⊗ S)) (p + q)) :=
  cross_boundary_second A B R S p q

/-- **Display II(3.7)** (p. 114). For a triple `(Y, B, F)` the connecting
map of the product triple sends `x × y` to the inclusion of
`(-1)^p x × ∂y`. Here `x` has degree `p` in any first pair `(X, A)`. -/
theorem display_II_3_7_triples {F : Set Y} (h : F ⊆ B) (p q : ℕ) :
    cross A B R S p (q + 1) (p + q + 1) rfl ≫
        (triple A h).singularHomologyδ (R ⊗ S) (p + q + 1) (p + q) rfl =
      (-1 : ℤ)^p • (((TopPair.ofSubset A).singularHomology R p ◁
        ((RelativeSuspension.innerTriple h).singularHomologyδ S (q + 1) q rfl ≫
          TopPair.singularHomologyMap (RelativeSuspension.innerIso h) S q)) ≫
        cross A (RelativeSuspension.subQ B F) R S p q (p + q) rfl ≫
          TopPair.singularHomologyMap (innerIncl A h) (R ⊗ S) (p + q)) :=
  cross_boundary A R S h p q

end TomDieck
