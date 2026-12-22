module

public import TopComb.GCW.FundamentalPrimary
public import TauCeti.AlgebraicTopology.Cellular.Dimension

/-!
# Detection of singular classes on a skeleton

The relative CW pair consisting of the whole complex and its n-skeleton has
no cells in degrees through n. Consequently restriction to the n-skeleton
detects degree-n singular cohomology classes relative to the original base.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Set

namespace TopComb.RelGCWComplex

open Fundamental

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G X] in
/-- No relative cells at or below the dimension of the designated skeleton. -/
theorem isEmpty_cell_relSkeletonLT {n j : ℕ} (hj : j < n) :
    IsEmpty ((K.relSkeletonLT n).cell j) := by
  refine ⟨fun i ↦ ?_⟩
  obtain ⟨h, h'⟩ := (K.relSkeletonLT n).charMap_center_mem j i
  rw [K.relSkeletonLT_skeletonLT, Nat.max_eq_right hj] at h
  rw [K.relSkeletonLT_skeletonLT, Nat.max_eq_right hj.le] at h'
  exact h' h

section Detection

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  (R M : ModuleCat.{0} k) [Module.Projective k R]

/-- Relative cohomology in a positive degree vanishes for the pair formed
by the whole space and the skeleton of that degree. -/
theorem isZero_above_skeleton (n : ℕ) :
    IsZero ((TopPair.ofInclusion (X := TopCat.of X) (K.skeletonLT_subset (n + 2))).singularCohomology
      R k M (n + 1)) := by
  let L := K.relSkeletonLT (n + 2)
  let := L.toRelCWComplex
  have h : IsEmpty (L.cell (n + 1)) := K.isEmpty_cell_relSkeletonLT (Nat.lt_succ_self _)
  have : IsEmpty (RelCWComplex.cell C (n + 1)) := ⟨fun i ↦ h.false i.1⟩
  have hz := isZero_singularCohomology_complexBasePair_succ_of_isEmpty_cell R M C n
  rw [complexBasePair_eq_ofInclusion] at hz
  exact hz

/-- Restriction to the n-skeleton detects a singular class of degree n. -/
theorem singularRestriction_injective (n : ℕ) :
    letI := K.toRelCWComplex
    Function.Injective (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (skeletonBasePairToComplex C (n + 1)) (n + 1)) := by
  let := K.toRelCWComplex
  let T := TopTriple.ofInclusions (X := TopCat.of X) (skeletonLT_zero_subset_skeletonLT C (n + 2))
    (RelCWComplex.skeletonLT C _).subset_complex
  have hZ : IsZero ((TopTriple.outerPair.obj T).singularCohomology R k M (n + 1)) := by
    have eq : TopTriple.outerPair.obj T =
        TopPair.ofInclusion (X := TopCat.of X) (K.skeletonLT_subset (n + 2)) := by
      unfold T
      rw [TopTriple.outerPair_obj_ofInclusions]
      congr 1
      exact K.coe_skeletonLT_toRelCWComplex (n + 2)
    rw [eq]
    exact K.isZero_above_skeleton R M n
  have hf : skeletonBasePairToComplex C (n + 1) = TopTriple.innerToTotal.app T := by
    apply TopPair.hom_ext_of_fst
    rw [skeletonBasePairToComplex_fst, TopTriple.innerToTotal_app_fst]
    rfl
  rw [hf]
  intro u v h
  have hc := T.singularCohomology_exact_total R k M (n + 1)
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 hc (u - v)
    ((map_sub (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopTriple.innerToTotal.app T) (n + 1)).hom _ _).trans (sub_eq_zero.mpr h))
  have hw0 : w = 0 := by
    exact (ModuleCat.isZero_iff_subsingleton).1 hZ |>.elim _ _
  exact sub_eq_zero.mp (hw.symm.trans ((congrArg _ hw0).trans (map_zero _)))

end Detection

end TopComb.RelGCWComplex
