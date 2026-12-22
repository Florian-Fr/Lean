module

public import TopComb.Homology.CrossFaces

/-!
# The external product boundary diagram in singular homology

The boundary of a product of relative classes, taken modulo the corner, is
the sum of the two external products in the faces with the Koszul sign. The
proof works with lifted representatives in all nonnegative bidegrees.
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

section Chains

variable {U V : C}
variable {p q i j n : ℕ}
  (hi : (ComplexShape.down ℕ).next p = i) (hj : (ComplexShape.down ℕ).next q = j)
  (hn : p + q = n + 1) (a : U ⟶ (chains X R).X p) (a' : U ⟶ (chains (TopCat.of A) R).X i)
  (b : V ⟶ (chains Y S).X q) (b' : V ⟶ (chains (TopCat.of B) S).X j)
  (ha : a' ≫ (push (TopPair.ofSubset A).map R).f i = a ≫ (chains X R).d p i)
  (hb : b' ≫ (push (TopPair.ofSubset B).map S).f j = b ≫ (chains Y S).d q j)

theorem leftTerm_represents (n : ℕ) :
    Represents ((innerPair.obj (cornerTriple A B)).singularChainComplex (R ⊗ S))
      ((productChain (TopCat.of A) Y R S a' b n ≫ (push (leftFace A B) (R ⊗ S)).f n) ≫
        ((innerPair.obj (cornerTriple A B)).singularChainComplexπ (R ⊗ S)).f n)
      ((relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
        leftTerm A B R S p q i n) := by
  have hx := (connecting_represents A R hi a a' ha).map
    ((TopPair.ofSubset (∅ : Set (TopCat.of A))).singularChainComplexπ R)
  have hy := relativeClass_represents B S hj b b' hb
  erw [leftTerm, tensorHom_comp_tensorHom_assoc, Category.comp_id, ← Category.assoc
    (relativeClass A R hi a a' ha)]
  exact map_crossAt_represents (∅ : Set (TopCat.of A)) B R S (leftFaceMap A B) n hx hy

theorem rightTerm_represents (n : ℕ) :
    Represents ((innerPair.obj (cornerTriple A B)).singularChainComplex (R ⊗ S))
      ((productChain X (TopCat.of B) R S a b' n ≫ (push (rightFace A B) (R ⊗ S)).f n) ≫
        ((innerPair.obj (cornerTriple A B)).singularChainComplexπ (R ⊗ S)).f n)
      ((relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
        rightTerm A B R S p q j n) := by
  have hx := relativeClass_represents A R hi a a' ha
  have hy := (connecting_represents B S hj b b' hb).map
    ((TopPair.ofSubset (∅ : Set (TopCat.of B))).singularChainComplexπ S)
  erw [rightTerm, tensorHom_comp_tensorHom_assoc, Category.comp_id, ← Category.assoc
    (relativeClass B S hj b b' hb)]
  exact map_crossAt_represents A (∅ : Set (TopCat.of B)) R S (rightFaceMap A B) n hx hy

include hn in
theorem corner_boundary_represents :
    Represents ((innerPair.obj (cornerTriple A B)).singularChainComplex (R ⊗ S))
      (boundaryChain A B R S a a' b b' n ≫
        ((innerPair.obj (cornerTriple A B)).singularChainComplexπ (R ⊗ S)).f n)
      ((relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
        cross A B R S p q (n + 1) hn ≫
          (cornerTriple A B).singularHomologyδ (R ⊗ S) (n + 1) n rfl) := by
  have h := boundaryChain_inclusion A B R S hi hj hn a a' b b' ha hb
  have hr : Represents (chains (pair A B).snd (R ⊗ S))
      (boundaryChain A B R S a a' b b' n)
      ((relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
        cross A B R S p q (n + 1) hn ≫ (pair A B).singularHomologyδ (R ⊗ S) (n + 1) n rfl) :=
    ⟨_, HomologicalComplex.liftCycles_i _ _ _ rfl (pair_boundary_cycle (R ⊗ S) (pair A B) n _ _ h),
      (cross_lifts_boundary A B R S hi hj hn a a' b b' ha hb).symm⟩
  rw [singularHomologyδ_eq_comp_singularHomologyπ _ _ (n + 1) n rfl]
  erw [← Category.assoc _ _ ((innerPair.obj (cornerTriple A B)).singularHomologyπ (R ⊗ S) n),
    ← Category.assoc _ _ ((innerPair.obj (cornerTriple A B)).singularHomologyπ (R ⊗ S) n)]
  exact hr.map ((innerPair.obj (cornerTriple A B)).singularChainComplexπ (R ⊗ S))

include hn in
theorem corner_lifts_boundary :
    (relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
        cross A B R S p q (n + 1) hn ≫
          (cornerTriple A B).singularHomologyδ (R ⊗ S) (n + 1) n rfl =
    (relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
        (leftTerm A B R S p q i n + (-1 : ℤ)^p • rightTerm A B R S p q j n) := by
  refine (corner_boundary_represents A B R S hi hj hn a a' b b' ha hb).unique ?_
  erw [boundaryChain, Preadditive.add_comp, Preadditive.zsmul_comp,
    Preadditive.comp_add, Preadditive.comp_zsmul]
  exact (leftTerm_represents A B R S hi hj a a' b b' ha hb n).add
    ((rightTerm_represents A B R S hi hj a a' b b' ha hb n).zsmul _)

end Chains

variable [∀ T : C, (tensorLeft T).PreservesEpimorphisms]
  [∀ T : C, (tensorRight T).PreservesEpimorphisms]

/-- **tom Dieck II(3.6).** The connecting map for the product relative to the corner
sends a product to the sum of the products from the two faces with the Koszul sign.
The missing face term in degree zero is interpreted as zero. -/
theorem cross_leibniz {p q i j n : ℕ} (hi : (ComplexShape.down ℕ).next p = i)
    (hj : (ComplexShape.down ℕ).next q = j) (hn : p + q = n + 1) :
    cross A B R S p q (n + 1) hn ≫
        (cornerTriple A B).singularHomologyδ (R ⊗ S) (n + 1) n rfl =
      leftTerm A B R S p q i n + (-1 : ℤ)^p • rightTerm A B R S p q j n := by
  obtain ⟨U, a, a', ha, h₁⟩ := exists_epi_relativeClass A R hi
  obtain ⟨V, b, b', hb, h₂⟩ := exists_epi_relativeClass B S hj
  have he : Epi (relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) := by
    rw [tensorHom_def]
    exact epi_comp ((tensorRight V).map (relativeClass A R hi a a' ha))
      ((tensorLeft _).map (relativeClass B S hj b b' hb))
  exact (cancel_epi _).mp (corner_lifts_boundary A B R S hi hj hn a a' b b' ha hb)

end TopComb.RelativeProduct
