module

public import TopComb.GCW.FundamentalRestriction

/-!
# Extending the comparison to the whole complex

The connecting class for extending a singular class from the n-skeleton is
detected by its evaluations on the relative (n+1)-cells. The cellular cocycle
condition makes all those evaluations zero. This gives a unique singular class
on the entire complex for each cellular class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Set

namespace TopComb.Fundamental

variable {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D]

/-- The triple consisting of the space, its n-skeleton, and its base. -/
abbrev wholeTriple (n : ℕ) : TopTriple.{0} :=
  TopTriple.ofInclusions (X := TopCat.of X) (skeletonLT_zero_subset_skeletonLT C (n + 1))
    (RelCWComplex.skeletonLT C _).subset_complex

theorem innerToTotal_whole (n : ℕ) :
    TopTriple.innerToTotal.app (wholeTriple C n) = skeletonBasePairToComplex C n := by
  apply TopPair.hom_ext_of_fst
  rw [skeletonBasePairToComplex_fst, TopTriple.innerToTotal_app_fst]
  rfl

/-- The inclusion of the triple with top space the next skeleton. -/
abbrev includeTriple (n : ℕ) : skeletonBaseTriple C n ⟶ wholeTriple C n :=
  TopTriple.homMk (𝟙 _) (𝟙 _)
    (TopCat.ofHom (ContinuousMap.inclusion (RelCWComplex.skeletonLT C _).subset_complex)) rfl rfl

theorem includeTriple_inner (n : ℕ) : TopTriple.innerPair.map (includeTriple C n) =
    𝟙 (skeletonBasePair C n) := by
  apply TopPair.hom_ext_of_fst
  rw [TopTriple.innerPair_map_fst]
  rfl

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  (R M : ModuleCat.{0} k) [Module.Projective k R]

/-- Restricting the Kronecker evaluation of the obstruction to the cells
computes the cellular coboundary. -/
theorem eval_whole_boundary (n : ℕ) (a : cellularChainGroup C R (n + 1) ⟶ M) :
    TopPair.singularHomologyMap (TopTriple.outerPair.map (includeTriple C (n + 1))) R (n + 2) ≫
      (TopTriple.outerPair.obj (wholeTriple C (n + 1))).singularKronecker k (n + 2)
        ((wholeTriple C (n + 1)).singularCohomologyδ R k M (n + 1) (n + 2) rfl
          (onSkeleton C R M n a)) =
      cellularDifferential C R (n + 1) ≫ a := by
  have hn := TopTriple.singularHomologyδ_naturality (includeTriple C (n + 1)) R (n + 2) (n + 1)
  erw [includeTriple_inner, TopPair.singularHomologyMap_id, Category.comp_id] at hn
  unfold onSkeleton
  erw [triple_δ, ← Category.assoc, ← hn, TopPair.singularKronecker_naturality,
    ← evaluation_apply, LinearEquiv.apply_symm_apply,
    cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap, skeletonBaseTripleδ_def,
    Category.assoc]
  rfl

end TopComb.Fundamental

namespace TopComb.RelGCWComplex

open Fundamental

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  (R M : ModuleCat.{0} k) [Module.Projective k R]

omit [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1] [Module.Projective k R] in
theorem isZero_homology_above_skeleton (n : ℕ) :
    letI := K.toRelCWComplex
    IsZero ((TopTriple.outerPair.obj (wholeTriple C n)).singularHomology R n) := by
  let := K.toRelCWComplex
  have e : TopTriple.outerPair.obj (wholeTriple C n) =
      TopPair.ofInclusion (X := TopCat.of X) (K.skeletonLT_subset (n + 1)) := by
    unfold wholeTriple
    rw [TopTriple.outerPair_obj_ofInclusions]
    congr 1
    exact K.coe_skeletonLT_toRelCWComplex (n + 1)
  rw [e]
  let L := K.relSkeletonLT (n + 1)
  let := L.toRelCWComplex
  have h : IsEmpty (L.cell n) := K.isEmpty_cell_relSkeletonLT (Nat.lt_succ_self _)
  have : IsEmpty (RelCWComplex.cell C n) := ⟨fun i ↦ h.false i.1⟩
  have hz := isZero_singularHomology_complexBasePair_of_isEmpty_cell C R n
  rw [complexBasePair_eq_ofInclusion] at hz
  exact hz

omit [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1] [Module.Projective k R] in
/-- Every relative class in the next degree comes from the next skeleton. -/
theorem epi_includeTriple (n : ℕ) :
    letI := K.toRelCWComplex
    Epi (TopPair.singularHomologyMap (TopTriple.outerPair.map (includeTriple C n)) R (n + 1)) := by
  let := K.toRelCWComplex
  let T := TopTriple.ofInclusions (X := TopCat.of X) (skeletonLT_subset_skeletonLT_succ C (n + 1))
    (RelCWComplex.skeletonLT C _).subset_complex
  have hZ : IsZero ((TopTriple.outerPair.obj T).singularHomology R (n + 1)) :=
    K.isZero_homology_above_skeleton R (n + 1)
  have he : TopTriple.outerPair.map (includeTriple C n) = TopTriple.innerToTotal.app T := by
    apply TopPair.hom_ext_of_fst
    rw [TopTriple.outerPair_map_fst, TopTriple.innerToTotal_app_fst]
    rfl
  rw [he]
  exact (T.singularHomology_exact_total R (n + 1)).epi_f (hZ.eq_of_tgt _ _)

/-- Every cellular cocycle determines a singular class on the entire pair. -/
theorem exists_on_whole (n : ℕ) :
    letI := K.toRelCWComplex
    ∀ a : cellularChainGroup C R (n + 1) ⟶ M, cellularDifferential C R (n + 1) ≫ a = 0 →
      ∃ u : (complexBasePair C).singularCohomology R k M (n + 1),
        TopPair.singularCohomologyMap (skeletonBasePairToComplex C (n + 1)) (n + 1) u =
          onSkeleton C R M n a := by
  let := K.toRelCWComplex
  intro a ha
  let T := wholeTriple C (n + 1)
  have hδ : T.singularCohomologyδ R k M (n + 1) (n + 2) rfl (onSkeleton C R M n a) = 0 := by
    have := (K.isZero_homology_above_skeleton R (n + 1)).projective
    have := K.epi_includeTriple R (n + 1)
    apply ((TopTriple.outerPair.obj (wholeTriple C (n + 1))).singularKronecker_bijective_succ_of_projective_homology
      R M (n + 1)).1
    rw [map_zero]
    refine (cancel_epi (TopPair.singularHomologyMap
      (TopTriple.outerPair.map (includeTriple C (n + 1))) R (n + 2))).1 ?_
    exact (eval_whole_boundary C R M n a).trans (ha.trans comp_zero.symm)
  obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (T.singularCohomology_exact_inner R k M (n + 1) (n + 2)) _ hδ
  rw [← innerToTotal_whole]
  exact ⟨u, hu⟩

end TopComb.RelGCWComplex
