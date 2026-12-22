module

public import TopComb.GCW.FundamentalPrimary

/-!
# Pullback of a fundamental class by a relative difference

For maps that agree on a subspace the singular chain difference factors through
relative chains. Pulling back a fundamental class along this factorization gives
a relative class. In absolute cohomology it is the first pullback minus the second.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.Fundamental

open RelGCWComplex.PairDifference

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {Y : Type} [TopologicalSpace Y] {M : ModuleCat.{0} k} {n : ℕ}
  {P : TopPair.{0}} {f g : P.fst ⟶ TopCat.of Y}

/-- Pull back along the relative chain difference. -/
def relativePull (e : homology (ModuleCat.of k k) (TopCat.of Y) n ⟶ M)
    (h : P.map ≫ f = P.map ≫ g) :
    P.singularCohomology (ModuleCat.of k k) k M n :=
  HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor k M).map (chains k P f g h).op) n
    (classOf (n := n) (T := TopCat.of Y) (R := ModuleCat.of k k) e)

theorem eval_relativePull (e : homology (ModuleCat.of k k) (TopCat.of Y) n ⟶ M)
    (h : P.map ≫ f = P.map ≫ g) :
    P.singularKronecker k n (relativePull (n := n) e h) =
      HomologicalComplex.homologyMap (chains k P f g h) n ≫ e := by
  rw [TopPair.singularKronecker_def]
  refine (TauCeti.ChainComplex.kronecker_naturality (chains k P f g h) n
    (classOf (n := n) (T := TopCat.of Y) (R := ModuleCat.of k k) e)).trans ?_
  have he := eval_classOf (n := n) (T := TopCat.of Y) (R := ModuleCat.of k k) e
  rw [TopCat.singularKronecker_def] at he
  erw [he]

omit [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1] in
theorem difference_cochains (M : ModuleCat.{0} k) (h : P.map ≫ f = P.map ≫ g) :
    (TauCeti.ChainComplex.linearYonedaFunctor k M).map (chains k P f g h).op ≫
        (TauCeti.ChainComplex.linearYonedaFunctor k M).map
          (P.singularChainComplexπ (ModuleCat.of k k)).op =
      TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k) (M := M) f -
        TopCat.singularCochainComplexMap g := by
  erw [← Functor.map_comp, ← op_comp, π_chains, op_sub, Functor.map_sub]
  rfl

/-- Passing to absolute cohomology gives the ordinary difference of the pullbacks. -/
theorem π_relativePull (e : homology (ModuleCat.of k k) (TopCat.of Y) n ⟶ M)
    (h : P.map ≫ f = P.map ≫ g) :
    P.singularCohomologyπ (ModuleCat.of k k) k M n (relativePull (n := n) e h) =
      pull (R := ModuleCat.of k k) (n := n) e f - pull (R := ModuleCat.of k k) (n := n) e g := by
  have he := congrArg (HomologicalComplex.homologyMap · n) (difference_cochains M h)
  rw [HomologicalComplex.homologyMap_comp] at he
  have hs := HomologicalComplex.homologyMap_sub
    (TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k) (M := M) f)
    (TopCat.singularCochainComplexMap g) n
  exact ConcreteCategory.congr_hom (he.trans hs)
    (classOf (n := n) (T := TopCat.of Y) (R := ModuleCat.of k k) e)

section Skeleton

variable {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [Topology.RelCWComplex C D]

/-- On the skeleton, the comparison sends the cellular difference to the
singular class pulled back along the relative chain difference. -/
theorem onSkeleton_difference (e : homology (ModuleCat.of k k) (TopCat.of Y) (n + 1) ⟶ M)
    {a b : (skeletonPair C (n + 1)).fst ⟶ TopCat.of Y}
    (h : (skeletonPair C (n + 1)).map ≫ a = (skeletonPair C (n + 1)).map ≫ b) :
    (skeletonBasePair C (n + 1)).singularCohomologyπ (ModuleCat.of k k) k M (n + 1)
        (onSkeleton C (ModuleCat.of k k) M n
          (HomologicalComplex.homologyMap (chains k (skeletonPair C (n + 1)) a b h) (n + 1) ≫ e)) =
      pull (R := ModuleCat.of k k) (n := n + 1) e a - pull (R := ModuleCat.of k k) (n := n + 1) e b := by
  let P := skeletonPair C (n + 1)
  have he : (evaluation C (ModuleCat.of k k) M n).symm
      (HomologicalComplex.homologyMap (chains k P a b h) (n + 1) ≫ e) =
      relativePull (n := n + 1) (P := P) e h := by
    apply (evaluation C (ModuleCat.of k k) M n).injective
    rw [LinearEquiv.apply_symm_apply, evaluation_apply, eval_relativePull]
  have hp := TopPair.singularCohomologyπ_naturality (R := ModuleCat.of k k) (k := k)
    (M := M) (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1)
  erw [skeletonBasePairToSkeletonPair_fst, TopCat.singularCohomologyMap_id, Category.comp_id] at hp
  unfold onSkeleton
  erw [he, ← ModuleCat.comp_apply, ← hp]
  exact π_relativePull (n := n + 1) (P := P) e h

end Skeleton

end TopComb.Fundamental
