module

public import TopComb.GCW.FundamentalComparison
public import TopComb.GCW.RealizationSequence

/-!
# The cellular-to-singular comparison on the skeleton

Forget equivariance, identify a cocycle with a class of the consecutive
skeletal pair by evaluation, and map this class into cohomology relative to
the base. The resulting map is well defined on cohomology. For the trivial
group this comparison is injective in every degree at least two.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.RelGCWComplex

open Fundamental

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  {k : Type} [CommRing k] {M : Rep.{0} k G}

/-- The underlying linear map on relative singular homology. -/
def forgetCochain {n : ℕ} (a : (K.cellularChains k).X n ⟶ M) :
    letI := K.toRelCWComplex
    cellularChainGroup C (ModuleCat.of k k) n ⟶ ModuleCat.of k M :=
  letI := K.toRelCWComplex
  ModuleCat.ofHom a.hom.toLinearMap

theorem forgetCochain_sub {n : ℕ} (a b : (K.cellularChains k).X n ⟶ M) :
    K.forgetCochain (a - b) = K.forgetCochain a - K.forgetCochain b := rfl

theorem forgetCochain_injective (n : ℕ) :
    Function.Injective (K.forgetCochain (n := n) (M := M)) := by
  intro a b h
  exact Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (congrArg ModuleCat.Hom.hom h))

theorem forgetCochain_surjective [Subsingleton G] (n : ℕ) :
    Function.Surjective (K.forgetCochain (n := n) (M := M)) := by
  intro a
  refine ⟨Rep.ofHom { toLinearMap := a.hom, isIntertwining' := ?_ }, rfl⟩
  intro g
  rw [Subsingleton.elim g 1, map_one, map_one]
  rfl

theorem forgetCochain_d {n : ℕ} (a : (K.cellularChains k).X n ⟶ M) :
    letI := K.toRelCWComplex
    K.forgetCochain ((K.cellularChains k).d (n + 1) n ≫ a) =
      cellularDifferential C (ModuleCat.of k k) n ≫ K.forgetCochain a := by
  let := K.toRelCWComplex
  apply ModuleCat.hom_ext
  unfold forgetCochain
  erw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    Rep.hom_comp_toLinearMap, K.cellularChains_d_hom]
  rfl

variable [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {N : ModuleCat.{0} k} (e : ModuleCat.of k M ⟶ N)

/-- Evaluate a cellular cocycle on the skeleton as a singular cohomology class. -/
def singularOfCycle {n : ℕ} (a : (K.cellularCochains k M).cycles (n + 2)) :
    letI := K.toRelCWComplex
    (skeletonBasePair C (n + 2)).singularCohomology (ModuleCat.of k k) k N
      (n + 2) :=
  letI := K.toRelCWComplex
  onSkeleton C (ModuleCat.of k k) N (n + 1)
    (K.forgetCochain (n := n + 2) ((K.cellularCochains k M).iCycles (n + 2) a) ≫ e)

theorem singularOfCycle_eq_of_same_class {n : ℕ}
    (a b : (K.cellularCochains k M).cycles (n + 2))
    (h : (K.cellularCochains k M).homologyπ (n + 2) a =
      (K.cellularCochains k M).homologyπ (n + 2) b) :
    K.singularOfCycle e a = K.singularOfCycle e b := by
  let := K.toRelCWComplex
  obtain ⟨v, hv⟩ := ((K.cellularCochains k M).moduleCat_homologyπ_eq_iff
    (CochainComplex.prev_nat_succ (n + 1)) a b).1 h
  let u := (K.cellularCochains k M).iCycles (n + 2)
  change (K.cellularChains k).X (n + 1) ⟶ M at v
  change (K.cellularChains k).d (n + 2) (n + 1) ≫ v = (u a : (K.cellularChains k).X (n + 2) ⟶ M) -
    u b at hv
  unfold singularOfCycle
  erw [← sub_eq_zero, ← onSkeleton_sub, ← Preadditive.sub_comp, ← K.forgetCochain_sub, ← hv,
    K.forgetCochain_d, Category.assoc]
  exact onSkeleton_boundary _ _ _ _ _

/-- Comparison from cellular cohomology to singular cohomology on the corresponding
skeleton, relative to the base. -/
def cellularComparison (n : ℕ) :
    letI := K.toRelCWComplex
    K.cellularCohomology k M (n + 2) →
      (skeletonBasePair C (n + 2)).singularCohomology (ModuleCat.of k k) k N
        (n + 2) :=
  letI := K.toRelCWComplex
  fun v ↦ K.singularOfCycle e (((K.cellularCochains k M).moduleCat_homologyπ_surjective
    (n + 2) v).choose)

theorem cellularComparison_apply {n : ℕ} (a : (K.cellularCochains k M).cycles (n + 2)) :
    K.cellularComparison e n ((K.cellularCochains k M).homologyπ (n + 2) a) =
      K.singularOfCycle e a :=
  K.singularOfCycle_eq_of_same_class e _ _
    (((K.cellularCochains k M).moduleCat_homologyπ_surjective (n + 2) _).choose_spec)

/-- Comparison is injective for a non-equivariant relative complex. -/
theorem cellularComparison_injective [Subsingleton G] [IsIso e] (n : ℕ) :
    Function.Injective (K.cellularComparison e n) := by
  let := K.toRelCWComplex
  intro x y
  let L := K.cellularCochains k M
  obtain ⟨a, rfl⟩ := L.moduleCat_homologyπ_surjective (n + 2) x
  obtain ⟨b, rfl⟩ := L.moduleCat_homologyπ_surjective (n + 2) y
  intro h
  rw [cellularComparison_apply, cellularComparison_apply] at h
  unfold singularOfCycle at h
  erw [← sub_eq_zero, ← onSkeleton_sub, ← Preadditive.sub_comp, ← K.forgetCochain_sub] at h
  obtain ⟨v, hv⟩ := boundary_of_onSkeleton_zero _ _ _ _ _ h
  obtain ⟨w, hw⟩ := K.forgetCochain_surjective (M := M) (n + 1) (v ≫ inv e)
  have hv' := congrArg (· ≫ inv e) hv
  erw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    ← hw, ← K.forgetCochain_d] at hv'
  exact (L.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ (n + 1)) a b).2
    ⟨w, K.forgetCochain_injective _ hv'⟩

theorem cellularComparison_zero (n : ℕ) :
    K.cellularComparison e n 0 = 0 := by
  let := K.toRelCWComplex
  let L := K.cellularCochains k M
  have h0 : K.forgetCochain (M := M) (n := n + 2) 0 = 0 := rfl
  erw [← map_zero (L.homologyπ (n + 2)).hom, K.cellularComparison_apply]
  unfold singularOfCycle onSkeleton
  erw [map_zero, h0, zero_comp, map_zero, map_zero]

end TopComb.RelGCWComplex
