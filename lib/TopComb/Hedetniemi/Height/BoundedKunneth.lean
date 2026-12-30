module

public import TopComb.Hedetniemi.Height.ConeTrivialization

/-!
# A bounded Künneth vanishing statement

If the relative cohomology of a pair vanishes in degrees at most `N`, then so does the relative
cohomology of its product with a space (`product_relative_cohomology_zero_at`).
-/

@[expose] public section

noncomputable section
open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
namespace TopComb.Hedetniemi.Height
open TopComb.Volovikov.Periodicity (Fp)
theorem product_relative_cohomology_zero_at
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} (f : C(X,Y)) (hf : ∀ x ∈ A, f x ∈ B) (n : ℕ)
    (hz : ∀ i ≤ n, ∀ (x : (TopPair.ofSubset (X := TopCat.of Y) B).singularCohomology (Fp 2) (ZMod 2)
        (Fp 2) i),
      TopPair.singularCohomologyMap (PairHomology.pairMap f hf) i x=0) :
    ∀ (x : (TopPair.ofSubset (X := TopCat.of (Y×Z)) (Prod.fst ⁻¹' B)).singularCohomology
        (Fp 2) (ZMod 2) (Fp 2) n),
      TopPair.singularCohomologyMap (PairHomology.pairMap (f.prodMap (ContinuousMap.id Z))
        (PairHomology.prodMap_mem f hf (ContinuousMap.id Z))) n x=0 := by
  apply relative_cohomology_zero_of_homology_zero
  let m := PairHomology.map (ZMod 2) (f.prodMap (ContinuousMap.id Z))
    (PairHomology.prodMap_mem f hf (ContinuousMap.id Z)) n
  have hker : Submodule.span (ZMod 2)
      {z : PairHomology.Rel (ZMod 2) (X×Z) (Prod.fst ⁻¹' A) n |
        ∃ (i j : ℕ) (h : i+j=n) (a : PairHomology.Rel (ZMod 2) X A i)
          (b : PairHomology.Abs (ZMod 2) Z j), z=PairHomology.cross (ZMod 2) A Z h a b}
      ≤ LinearMap.ker m := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,j,h,a,b,rfl⟩
    apply LinearMap.mem_ker.mpr
    change PairHomology.map (ZMod 2) (f.prodMap (ContinuousMap.id Z))
      (PairHomology.prodMap_mem f hf (ContinuousMap.id Z)) n
        (PairHomology.cross (ZMod 2) A Z h a b)=0
    rw [PairHomology.map_cross (ZMod 2) h f hf (ContinuousMap.id Z)]
    have h0 : PairHomology.map (ZMod 2) f hf i a=0 :=
      relative_homology_zero_of_cohomology_zero (PairHomology.pairMap f hf) i (hz i (by omega)) a
    rw [h0,map_zero,LinearMap.zero_apply]
  rw [PairHomology.span_cross] at hker
  intro y
  change m y=0
  exact LinearMap.mem_ker.mp (hker (Submodule.mem_top : y∈⊤))

end TopComb.Hedetniemi.Height
