module

public import TopComb.Homology.CrossChains

/-!
# The shuffle product on lifted cycles

A relative class is represented by an absolute chain whose boundary is
lifted to the subspace. The shuffle of two such representatives gives
the relative homology product.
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

/-- Both projections of absolute chains followed by the two-pair shuffle agree
with the absolute shuffle followed by projection to the product pair. -/
theorem π_tensor_π_shuffle :
    ((TopPair.ofSubset A).singularChainComplexπ R ⊗ₘ
      (TopPair.ofSubset B).singularChainComplexπ S) ≫ shuffle A B R S =
    TopCat.shuffle X Y R S ≫ (pair A B).singularChainComplexπ (R ⊗ S) := by
  have h₁ :
      ((TopPair.ofSubset A).singularChainComplexπ R ⊗ₘ 𝟙 (chains Y S)) ≫
          (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
            (TopPair.ofSubset B).singularChainComplexπ S) =
        ((TopPair.ofSubset A).singularChainComplexπ R ⊗ₘ
          (TopPair.ofSubset B).singularChainComplexπ S) := by
    refine (mapBifunctorMap_comp _ _ _ _ _ _).symm.trans ?_
    erw [Category.comp_id, Category.id_comp]
    rfl
  have hπ := TopPair.singularChainComplexπ_pair_naturality (leftIncl A B) (R ⊗ S)
  have he : TopPair.Hom.fst (leftIncl A B) = 𝟙 (X ⊗ Y) := TopPair.ofSubsetMap_fst _ _
  have hi := push_id (X ⊗ Y) (R ⊗ S)
  unfold push at hi
  erw [he, hi, Category.id_comp] at hπ
  have h₂ := TopCat.singularChainComplexπ_tensorHom_id_shuffleRel X Y A R S
  refine (h₁.symm =≫ _).trans <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (id_tensor_π_shuffle A B R S)).trans ?_
  unfold raw
  exact (Category.assoc _ _ _).symm.trans <| (h₂ =≫ _).trans <|
    (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) hπ.symm

/-- The shuffle of representatives modulo the two subspaces. -/
theorem shuffle_lifts {p q n : ℕ} (a : U ⟶ (chains X R).X p) (b : V ⟶ (chains Y S).X q) :
    tensorChain ((TopPair.ofSubset A).singularChainComplex R)
        ((TopPair.ofSubset B).singularChainComplex S)
        (a ≫ ((TopPair.ofSubset A).singularChainComplexπ R).f p)
        (b ≫ ((TopPair.ofSubset B).singularChainComplexπ S).f q) n ≫
      (shuffle A B R S).f n =
    productChain X Y R S a b n ≫ ((pair A B).singularChainComplexπ (R ⊗ S)).f n := by
  have h := tensorChain_map (K := chains X R) (L := chains Y S)
    ((TopPair.ofSubset A).singularChainComplexπ R) ((TopPair.ofSubset B).singularChainComplexπ S)
    a b n
  erw [← h, Category.assoc, ← HomologicalComplex.comp_f, π_tensor_π_shuffle,
    HomologicalComplex.comp_f, productChain, Category.assoc]

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
/-- A relative class carried by a chain with a lift of its boundary. -/
def relativeClass {p i : ℕ} (hi : (ComplexShape.down ℕ).next p = i)
    (a : U ⟶ (chains X R).X p) (a' : U ⟶ (chains (TopCat.of A) R).X i)
    (ha : a' ≫ (push (TopPair.ofSubset A).map R).f i = a ≫ (chains X R).d p i) :
    U ⟶ (TopPair.ofSubset A).singularHomology R p :=
  ((TopPair.ofSubset A).singularChainComplex R).liftCycles
    (a ≫ ((TopPair.ofSubset A).singularChainComplexπ R).f p) i hi
    (pair_cycle' R (TopPair.ofSubset A) p a a' ha) ≫
      ((TopPair.ofSubset A).singularChainComplex R).homologyπ p

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

omit [HasCoproducts.{w} C] [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
/-- A chain map from a tensor product sends a product of classes to the class
of the image of the elementary tensor. -/
theorem map_cross_lifts {K L M : ChainComplex C ℕ} [HasTensor K L]
    (f : HomologicalComplex.tensorObj K L ⟶ M) {p q n i j k : ℕ}
    (hi : (ComplexShape.down ℕ).next p = i) (hj : (ComplexShape.down ℕ).next q = j)
    (hk : (ComplexShape.down ℕ).next n = k) (hn : p + q = n)
    (a : U ⟶ K.X p) (b : V ⟶ L.X q) (c : U ⊗ V ⟶ M.X n)
    (ha : a ≫ K.d p i = 0) (hb : b ≫ L.d q j = 0) (hc : c ≫ M.d n k = 0)
    (he : tensorChain K L a b n ≫ f.f n = c) :
    ((K.liftCycles a i hi ha ≫ K.homologyπ p) ⊗ₘ (L.liftCycles b j hj hb ≫ L.homologyπ q)) ≫
      homologyCross K L p q n hn ≫ homologyMap f n =
    M.liftCycles c k hk hc ≫ M.homologyπ n := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, homologyπ_tensorHom_homologyCross_assoc,
    homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (M.iCycles n), Category.assoc, cyclesMap_i, Category.assoc,
    cyclesCross_iCycles_assoc, tensorHom_comp_tensorHom_assoc, liftCycles_i, liftCycles_i,
    liftCycles_i, ← Category.assoc]
  simpa only [tensorChain, dite_eq_left hn] using he

variable {p q i j n : ℕ}
  (hi : (ComplexShape.down ℕ).next p = i) (hj : (ComplexShape.down ℕ).next q = j)
  (hn : p + q = n + 1) (a : U ⟶ (chains X R).X p) (a' : U ⟶ (chains (TopCat.of A) R).X i)
  (b : V ⟶ (chains Y S).X q) (b' : V ⟶ (chains (TopCat.of B) S).X j)
  (ha : a' ≫ (push (TopPair.ofSubset A).map R).f i = a ≫ (chains X R).d p i)
  (hb : b' ≫ (push (TopPair.ofSubset B).map S).f j = b ≫ (chains Y S).d q j)

include hi hj hn ha hb in
/-- **tom Dieck II(3.6).** On the external product of two relative classes
the connecting map is represented by the signed sum of the two face products. -/
theorem cross_lifts_boundary :
    (relativeClass A R hi a a' ha ⊗ₘ relativeClass B S hj b b' hb) ≫
      cross A B R S p q (n + 1) hn ≫ (pair A B).singularHomologyδ (R ⊗ S) (n + 1) n rfl =
    (chains (pair A B).snd (R ⊗ S)).liftCycles (boundaryChain A B R S a a' b b' n) _ rfl
        (pair_boundary_cycle (R ⊗ S) (pair A B) n _ _
          (boundaryChain_inclusion A B R S hi hj hn a a' b b' ha hb)) ≫
      (chains (pair A B).snd (R ⊗ S)).homologyπ n := by
  have h := boundaryChain_inclusion A B R S hi hj hn a a' b b' ha hb
  have h₁ := map_cross_lifts (shuffle A B R S) hi hj (ChainComplex.next_nat_succ n) hn
    _ _ _ (pair_cycle' R (TopPair.ofSubset A) p a a' ha)
    (pair_cycle' S (TopPair.ofSubset B) q b b' hb)
    (pair_cycle (R ⊗ S) (pair A B) n _ _ h) (shuffle_lifts A B R S a b)
  exact (Category.assoc _ _ _).symm.trans <| (h₁ =≫ _).trans <|
    (Category.assoc _ _ _).trans <| liftCycles_singularHomologyδ (R ⊗ S) (pair A B) n _ _ h

end TopComb.RelativeProduct
