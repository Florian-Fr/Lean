module

public import TopComb.Homology.CrossTensor

/-!
# The boundary in the union of the two faces

The two terms of the Leibniz formula each land in a face of the product
pair. Their sum represents the absolute boundary in the union, even when
the two terms are not separately cycles there.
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

variable {U V : C}

/-- Singular chains of a space. -/
abbrev chains (X : TopCat.{w}) (R : C) := (TopCat.toSSet.obj X).chainComplex R

/-- The chain map of a continuous map. -/
abbrev push (f : X ⟶ Y) (R : C) := SSet.chainComplexMap (TopCat.toSSet.map f) R

/-- The degree-`n` component of the shuffle product. -/
def productChain (X Y : TopCat.{w}) (R S : C) {p q : ℕ}
    (a : U ⟶ (chains X R).X p) (b : V ⟶ (chains Y S).X q) (n : ℕ) :
    U ⊗ V ⟶ (chains (X ⊗ Y) (R ⊗ S)).X n :=
  tensorChain (chains X R) (chains Y S) a b n ≫ (TopCat.shuffle X Y R S).f n

/-- Naturality of the shuffle product of chains. -/
theorem productChain_map {X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    {p q : ℕ} (a : U ⟶ (chains X R).X p) (b : V ⟶ (chains Y S).X q) (n : ℕ) :
    productChain X Y R S a b n ≫ (push (f ⊗ₘ g) (R ⊗ S)).f n =
      productChain X' Y' R S (a ≫ (push f R).f p) (b ≫ (push g S).f q) n := by
  unfold productChain push
  rw [Category.assoc, ← HomologicalComplex.comp_f, ← TopCat.shuffle_naturality,
    HomologicalComplex.comp_f, ← Category.assoc]
  exact congrArg (· ≫ _) (tensorChain_map (push f R) (push g S) a b n)

/-- The two-term differential formula on absolute singular chains. -/
theorem productChain_d {p q i j n : ℕ} (hi : (ComplexShape.down ℕ).next p = i)
    (hj : (ComplexShape.down ℕ).next q = j) (hn : p + q = n + 1)
    (a : U ⟶ (chains X R).X p) (b : V ⟶ (chains Y S).X q) :
    productChain X Y R S a b (n + 1) ≫ (chains (X ⊗ Y) (R ⊗ S)).d (n + 1) n =
      productChain X Y R S (a ≫ (chains X R).d p i) b n +
        (-1 : ℤ)^p • productChain X Y R S a (b ≫ (chains Y S).d q j) n := by
  unfold productChain
  erw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc,
    tensorChain_d hi hj hn a b,
    Preadditive.add_comp, Preadditive.zsmul_comp]

/-- The inclusion `A × Y → A × Y ∪ X × B`. -/
def leftFace : TopCat.of A ⊗ Y ⟶ (pair A B).snd :=
  TopCat.ofHom ⟨fun z ↦ ⟨(z.1.1, z.2), Or.inl z.1.2⟩, by fun_prop⟩

/-- The inclusion `X × B → A × Y ∪ X × B`. -/
def rightFace : X ⊗ TopCat.of B ⟶ (pair A B).snd :=
  TopCat.ofHom ⟨fun z ↦ ⟨(z.1, z.2.1), Or.inr z.2.2⟩, by fun_prop⟩

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
theorem push_comp {Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (T : C) :
    push f T ≫ push g T = push (f ≫ g) T := by
  unfold push
  rw [CategoryTheory.Functor.map_comp]
  exact (((SSet.chainComplexFunctor C).obj T).map_comp _ _).symm

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
theorem push_id (X : TopCat.{w}) (T : C) : push (𝟙 X) T = 𝟙 (chains X T) := by
  unfold push
  rw [CategoryTheory.Functor.map_id]
  exact ((SSet.chainComplexFunctor C).obj T).map_id _

variable {p q i j n : ℕ}
  (hi : (ComplexShape.down ℕ).next p = i) (hj : (ComplexShape.down ℕ).next q = j)
  (hn : p + q = n + 1) (a : U ⟶ (chains X R).X p) (a' : U ⟶ (chains (TopCat.of A) R).X i)
  (b : V ⟶ (chains Y S).X q) (b' : V ⟶ (chains (TopCat.of B) S).X j)
  (ha : a' ≫ (push (TopPair.ofSubset A).map R).f i = a ≫ (chains X R).d p i)
  (hb : b' ≫ (push (TopPair.ofSubset B).map S).f j = b ≫ (chains Y S).d q j)

/-- The sum of the two face contributions in `Cₙ(A × Y ∪ X × B)`. -/
def boundaryChain (n : ℕ) : U ⊗ V ⟶ (chains (pair A B).snd (R ⊗ S)).X n :=
  productChain (TopCat.of A) Y R S a' b n ≫ (push (leftFace A B) (R ⊗ S)).f n +
    (-1 : ℤ)^p • (productChain X (TopCat.of B) R S a b' n ≫
      (push (rightFace A B) (R ⊗ S)).f n)

include hi hj hn ha hb in
/-- **tom Dieck II(3.6), on chains.** The boundary of the shuffle of two
lifted relative cycles is `∂a × b + (-1)^p a × ∂b` in the union of the faces. -/
theorem boundaryChain_inclusion :
    boundaryChain A B R S a a' b b' n ≫ (push (pair A B).map (R ⊗ S)).f n =
      productChain X Y R S a b (n + 1) ≫ (chains (X ⊗ Y) (R ⊗ S)).d (n + 1) n := by
  have hl : leftFace A B ≫ (pair A B).map = (TopPair.ofSubset A).map ⊗ₘ 𝟙 Y := rfl
  have hr : rightFace A B ≫ (pair A B).map = 𝟙 X ⊗ₘ (TopPair.ofSubset B).map := rfl
  rw [productChain_d R S hi hj hn, boundaryChain, Preadditive.add_comp, Preadditive.zsmul_comp,
    Category.assoc, Category.assoc, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
    push_comp, push_comp, hl, hr]
  erw [productChain_map, productChain_map, push_id, push_id, HomologicalComplex.id_f,
    HomologicalComplex.id_f, Category.comp_id, Category.comp_id, ha, hb]
  rfl

end TopComb.RelativeProduct
