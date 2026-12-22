module

public import TopComb.GCW.FundamentalKronecker
public import TauCeti.AlgebraicTopology.Cellular.Homology
public import TauCeti.AlgebraicTopology.Cellular.Projective

/-!
# Comparing cellular cochains with singular cohomology on the skeleton

A cochain of positive degree n is a class on the consecutive skeletal pair,
by the universal coefficient theorem. Its image on the n-skeleton relative
to the base vanishes exactly when the cochain is a cellular coboundary.
The converse uses the long exact sequence of the triple, adjointness of
the connecting maps, and the splitting of cellular cycles over a hereditary ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology

namespace TopComb.Fundamental

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (R M : ModuleCat.{0} k) [Module.Projective k R]

/-- Evaluation on the consecutive skeletal pair is an isomorphism in its cell degree. -/
def evaluation (n : ℕ) :
    (skeletonPair C (n + 1)).singularCohomology R k M (n + 1) ≃ₗ[k]
      (cellularChainGroup C R (n + 1) ⟶ M) := by
  have := (isZero_singularHomology_skeletonPair_of_ne C R (n := n + 1)
    (k := n) (by omega)).projective
  exact (skeletonPair C (n + 1)).singularKroneckerEquivSuccOfProjectiveHomology R M n

theorem evaluation_apply (n : ℕ)
    (u : (skeletonPair C (n + 1)).singularCohomology R k M (n + 1)) :
    evaluation C R M n u = (skeletonPair C (n + 1)).singularKronecker k (n + 1) u := by
  unfold evaluation
  have := (isZero_singularHomology_skeletonPair_of_ne C R (n := n + 1) (k := n) (by omega)).projective
  exact TopPair.singularKroneckerEquivSuccOfProjectiveHomology_apply _ _ _ _ _

/-- The singular class associated to a cellular cochain on the top skeleton. -/
def onSkeleton (n : ℕ) (a : cellularChainGroup C R (n + 1) ⟶ M) :
    (skeletonBasePair C (n + 1)).singularCohomology R k M (n + 1) :=
  TopPair.singularCohomologyMap (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1)
    ((evaluation C R M n).symm a)

theorem onSkeleton_sub (n : ℕ) (a b : cellularChainGroup C R (n + 1) ⟶ M) :
    onSkeleton C R M n (a - b) = onSkeleton C R M n a - onSkeleton C R M n b := by
  unfold onSkeleton
  rw [map_sub, map_sub]

/-- Any homomorphism on the cellular cycles extends over the cellular chains. -/
theorem extend_cycles (n : ℕ) (g : (skeletonBasePair C n).singularHomology R n ⟶ M) :
    ∃ b : cellularChainGroup C R n ⟶ M,
      TopPair.singularHomologyMap (skeletonBasePairToSkeletonPair C n) R n ≫ b = g := by
  let L := cellularChainComplex C R
  have : ∀ j, Projective (L.X j) := fun j ↦ projective_cellularChainComplex_X C R j
  have : IsSplitMono (L.iCycles n) := by infer_instance
  refine ⟨eqToHom (cellularChainComplex_X C R n).symm ≫
    retraction (L.iCycles n) ≫ (cellularCyclesIso C R n).hom ≫ g, ?_⟩
  rw [← Category.assoc, ← cellularCyclesIso_inv_comp_iCycles, Category.assoc,
    IsSplitMono.id_assoc, Iso.inv_hom_id_assoc]

/-- The map from cellular cochains to singular cohomology on the skeleton
annihilates all cellular coboundaries. -/
theorem onSkeleton_boundary (n : ℕ) (b : cellularChainGroup C R (n + 1) ⟶ M) :
    onSkeleton C R M (n + 1) (cellularDifferential C R (n + 1) ≫ b) = 0 := by
  let T := skeletonBaseTriple C (n + 1)
  let v := onSkeleton C R M n b
  have h : (evaluation C R M (n + 1)).symm (cellularDifferential C R (n + 1) ≫ b) =
      T.singularCohomologyδ R k M (n + 1) (n + 2) rfl v := by
    apply (evaluation C R M (n + 1)).injective
    erw [LinearEquiv.apply_symm_apply, evaluation_apply]
    erw [triple_δ R M T (n + 1) v]
    unfold v onSkeleton
    erw [TopPair.singularKronecker_naturality, ← evaluation_apply,
      LinearEquiv.apply_symm_apply, cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap,
      skeletonBaseTripleδ_def, Category.assoc]
  unfold onSkeleton
  rw [h, skeletonBasePairToSkeletonPair_succ]
  exact ConcreteCategory.congr_hom (T.singularCohomologyδ_comp R k M (n + 1) (n + 2) rfl) v

/-- Conversely, a top cochain with zero singular class is a cellular coboundary. -/
theorem boundary_of_onSkeleton_zero (n : ℕ) (a : cellularChainGroup C R (n + 1) ⟶ M)
    (h : onSkeleton C R M n a = 0) :
    ∃ b : cellularChainGroup C R n ⟶ M, cellularDifferential C R n ≫ b = a := by
  let T := skeletonBaseTriple C n
  unfold onSkeleton at h
  rw [skeletonBasePairToSkeletonPair_succ] at h
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (T.singularCohomology_exact_outer R k M n (n + 1) rfl) _ h
  change T.singularCohomologyδ R k M n (n + 1) rfl v = (evaluation C R M n).symm a at hv
  obtain ⟨b, hb⟩ := extend_cycles C R M n ((TopTriple.innerPair.obj T).singularKronecker k n v)
  have he := triple_δ R M T n v
  erw [hv, ← evaluation_apply, LinearEquiv.apply_symm_apply] at he
  refine ⟨b, ?_⟩
  erw [cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap,
    skeletonBaseTripleδ_def, Category.assoc, hb]
  exact he.symm

end TopComb.Fundamental
