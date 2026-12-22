module

public import TopComb.GCW.FundamentalIdentification

/-!
# Bijectivity of the ordinary comparison

Every relative singular class on the whole complex lifts on the skeleton to
a class for the pair of consecutive skeleta. Its Kronecker evaluation is a
cellular cocycle. Thus the comparison used in the fundamental class formulas
is bijective for the trivial group and an isomorphism of coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Set

namespace TopComb.Fundamental

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (R M : ModuleCat.{0} k) [Module.Projective k R]

/-- Every singular class on the top skeleton comes from a cellular cochain. -/
theorem onSkeleton_surjective (n : ℕ) : Function.Surjective (onSkeleton C R M n) := by
  have : Projective ((cellularChainComplex C R).X n) := projective_cellularChainComplex_X C R n
  have : Projective ((skeletonBasePair C n).singularHomology R n) :=
    Projective.of_iso (cellularCyclesIso C R n)
      ((cellularChainComplex C R).projective_cycles_of_hasProjectiveDimensionLE_one n)
  have hz := (skeletonBasePair C n).isZero_singularCohomology_succ_of_projective_homology R M n
    (isZero_singularHomology_skeletonBasePair_of_lt C R (Nat.lt_succ_self n))
  intro u
  let T := skeletonBaseTriple C n
  have he : Epi (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopTriple.totalToOuter.app T) (n + 1)) :=
    (T.singularCohomology_exact_total R k M (n + 1)).epi_f (hz.eq_of_tgt _ _)
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective _).1 he u
  refine ⟨evaluation C R M n v, ?_⟩
  unfold onSkeleton
  erw [LinearEquiv.symm_apply_apply, skeletonBasePairToSkeletonPair_succ]
  exact hv

/-- The cellular cochain lifting a class on the entire complex is closed. -/
theorem closed_of_extends (n : ℕ) (a : cellularChainGroup C R (n + 1) ⟶ M)
    (u : (complexBasePair C).singularCohomology R k M (n + 1))
    (hu : onSkeleton C R M n a =
      TopPair.singularCohomologyMap (skeletonBasePairToComplex C (n + 1)) (n + 1) u) :
    cellularDifferential C R (n + 1) ≫ a = 0 := by
  let T := wholeTriple C (n + 1)
  have hz : T.singularCohomologyδ R k M (n + 1) (n + 2) rfl (onSkeleton C R M n a) = 0 := by
    rw [hu, ← innerToTotal_whole]
    exact ConcreteCategory.congr_hom (T.comp_singularCohomologyδ R k M (n + 1) (n + 2)) u
  erw [← eval_whole_boundary C R M n a, hz, map_zero, comp_zero]
  rfl

end TopComb.Fundamental

namespace TopComb.RelGCWComplex

open Fundamental

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Subsingleton G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {M : Rep.{0} k G} {N : ModuleCat.{0} k} (e : ModuleCat.of k M ⟶ N) [IsIso e]

/-- The ordinary cellular-to-singular comparison is bijective from degree two on. -/
theorem singularComparison_bijective (n : ℕ) : Function.Bijective (K.singularComparison e n) := by
  let := K.toRelCWComplex
  refine ⟨K.singularComparison_injective e n, fun u ↦ ?_⟩
  let r := TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := N)
    (skeletonBasePairToComplex C (n + 2)) (n + 2)
  obtain ⟨a, ha⟩ := onSkeleton_surjective C (ModuleCat.of k k) N (n + 1) (r u)
  have hd := closed_of_extends C (ModuleCat.of k k) N (n + 1) a u ha
  obtain ⟨b, hb⟩ := K.forgetCochain_surjective (M := M) (n + 2) (a ≫ inv e)
  let L := K.cellularCochains k M
  have hdb : (K.cellularChains k).d (n + 3) (n + 2) ≫ b = 0 := by
    apply K.forgetCochain_injective
    rw [K.forgetCochain_d, hb, ← Category.assoc, hd, zero_comp]
    rfl
  let z := L.moduleCatCyclesMk (n := n + 2) b (n + 3) (by simp) hdb
  refine ⟨L.homologyπ (n + 2) z, K.singularRestriction_injective (ModuleCat.of k k) N (n + 1) ?_⟩
  erw [K.singularComparison_restrict, K.cellularComparison_apply]
  unfold singularOfCycle z
  erw [L.iCycles_moduleCatCyclesMk, hb, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ha

end TopComb.RelGCWComplex
