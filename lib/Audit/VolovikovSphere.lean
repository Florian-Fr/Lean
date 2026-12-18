import TopComb.Volovikov.AcyclicRepresentation
import TopComb.Volovikov.BorelChains
import TopComb.Volovikov.BorelComparison
import TopComb.Volovikov.BorelEpi
import TopComb.Volovikov.CharacterCover
import TopComb.Volovikov.CharacterIndex
import TopComb.Volovikov.CharacterRefinement
import TopComb.Volovikov.CochainDescent
import TopComb.Volovikov.CohomologySphere
import TopComb.Volovikov.EquivariantChains
import TopComb.Volovikov.FieldAcyclic
import TopComb.Volovikov.FinitisticSphere
import TopComb.Volovikov.InfiniteExample
import TopComb.Volovikov.Orientation
import TopComb.Volovikov.PrimaryComparison
import TopComb.Volovikov.PrimaryHomotopy
import TopComb.Volovikov.PrimaryLift
import TopComb.Volovikov.PrimaryObstruction
import TopComb.Volovikov.ResolutionLift
import TopComb.Volovikov.SerreEdge
import TopComb.Volovikov.SerreEdgeBorel
import TopComb.Volovikov.SerreRows
import TopComb.Volovikov.SphereIndex
import TopComb.Volovikov.ZeroSphere

/-!
# Axiom audit for Volovikov's lemma and the two-row Serre sequence

The modules include the cohomology-sphere obstruction, the field coefficient
and chain comparisons, the character covers, and the example `EG × Sⁿ`.
-/

#check TopComb.Volovikov.le_volovikovIndex_of_acyclicThrough
/--
info: 'TopComb.Volovikov.le_volovikovIndex_of_acyclicThrough' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.le_volovikovIndex_of_acyclicThrough

#check TopComb.Volovikov.exists_common_zero_of_acyclicThrough
/--
info: 'TopComb.Volovikov.exists_common_zero_of_acyclicThrough' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_common_zero_of_acyclicThrough

#check TopComb.exists_eq_zero_of_representation_of_acyclicThrough
/--
info: 'TopComb.exists_eq_zero_of_representation_of_acyclicThrough' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_zero_of_representation_of_acyclicThrough

#check TopComb.Volovikov.borelProjectionChainMap
/--
info: 'TopComb.Volovikov.borelProjectionChainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.borelProjectionChainMap

#check TopComb.Volovikov.borelProjectionChainMap_comp_augmentation
/--
info: 'TopComb.Volovikov.borelProjectionChainMap_comp_augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.borelProjectionChainMap_comp_augmentation

#check TopComb.Volovikov.borelProjectionCoinvariantsArrowIso
/--
info: 'TopComb.Volovikov.borelProjectionCoinvariantsArrowIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.borelProjectionCoinvariantsArrowIso

#check TopComb.Volovikov.splitEpi_borelBaseProj_singularHomologyMap_of_augmented_chainMap
/--
info: 'TopComb.Volovikov.splitEpi_borelBaseProj_singularHomologyMap_of_augmented_chainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.splitEpi_borelBaseProj_singularHomologyMap_of_augmented_chainMap

#check TopComb.Volovikov.epi_borelBaseProj_singularHomologyMap_of_augmented_chainMap
/--
info: 'TopComb.Volovikov.epi_borelBaseProj_singularHomologyMap_of_augmented_chainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.epi_borelBaseProj_singularHomologyMap_of_augmented_chainMap

#check TopComb.Volovikov.exists_augmented_lift_of_equivariant
/--
info: 'TopComb.Volovikov.exists_augmented_lift_of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_augmented_lift_of_equivariant

#check TopComb.Volovikov.epi_borelBaseProj_of_equivariant
/--
info: 'TopComb.Volovikov.epi_borelBaseProj_of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.epi_borelBaseProj_of_equivariant

#check TopComb.Volovikov.exists_augmented_chainMap_epi_of_injective_borelBaseProj
/--
info: 'TopComb.Volovikov.exists_augmented_chainMap_epi_of_injective_borelBaseProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_augmented_chainMap_epi_of_injective_borelBaseProj

#check TopComb.Volovikov.exists_nonzero_character_function_at
/--
info: 'TopComb.Volovikov.exists_nonzero_character_function_at' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_nonzero_character_function_at

#check TopComb.Volovikov.exists_character_cover_of_compactSpace
/--
info: 'TopComb.Volovikov.exists_character_cover_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_character_cover_of_compactSpace

#check TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_epi
/--
info: 'TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_epi

#check TopComb.Volovikov.exists_common_zero_of_borelBaseProj_epi_all
/--
info: 'TopComb.Volovikov.exists_common_zero_of_borelBaseProj_epi_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_common_zero_of_borelBaseProj_epi_all

#check TopComb.Volovikov.HasFiniteCharacterCover

#check TopComb.Volovikov.exists_character_cover_of_finitistic_orbits
/--
info: 'TopComb.Volovikov.exists_character_cover_of_finitistic_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_character_cover_of_finitistic_orbits

#check TopComb.Volovikov.exists_character_cover_of_finitistic
/--
info: 'TopComb.Volovikov.exists_character_cover_of_finitistic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_character_cover_of_finitistic

#check TopComb.Volovikov.exists_character_cover_of_coveringDimLE
/--
info: 'TopComb.Volovikov.exists_character_cover_of_coveringDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_character_cover_of_coveringDimLE

#check TopComb.Volovikov.exists_character_cover_of_coveringDimLE_orbits
/--
info: 'TopComb.Volovikov.exists_character_cover_of_coveringDimLE_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_character_cover_of_coveringDimLE_orbits

#check TopComb.Volovikov.exists_coboundary_of_pullback_coboundary
/--
info: 'TopComb.Volovikov.exists_coboundary_of_pullback_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_coboundary_of_pullback_coboundary

#check TopComb.Volovikov.fieldCohomology

#check TopComb.Volovikov.AcyclicThrough

#check TopComb.Volovikov.IsCohomologySphere

#check TopComb.Volovikov.volovikovIndex_eq_top_of_equivariant
/--
info: 'TopComb.Volovikov.volovikovIndex_eq_top_of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_eq_top_of_equivariant

#check TopComb.Volovikov.volovikovIndex_lt_top_of_compactSpace
/--
info: 'TopComb.Volovikov.volovikovIndex_lt_top_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_lt_top_of_compactSpace

#check TopComb.Volovikov.not_equivariant_of_cohomology_vanishing
/--
info: 'TopComb.Volovikov.not_equivariant_of_cohomology_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.not_equivariant_of_cohomology_vanishing

#check TopComb.Volovikov.not_equivariant_of_cohomologySphere
/--
info: 'TopComb.Volovikov.not_equivariant_of_cohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.not_equivariant_of_cohomologySphere

#check TopComb.Volovikov.exists_augmented_map_of_equivariant
/--
info: 'TopComb.Volovikov.exists_augmented_map_of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_augmented_map_of_equivariant

#check TopComb.Volovikov.quasiIsoAt_zero_augmentation
/--
info: 'TopComb.Volovikov.quasiIsoAt_zero_augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.quasiIsoAt_zero_augmentation

#check TopComb.Volovikov.exactAt_product_of_isZero
/--
info: 'TopComb.Volovikov.exactAt_product_of_isZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exactAt_product_of_isZero

#check TopComb.Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology
/--
info: 'TopComb.Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology

#check TopComb.Volovikov.isZero_singularHomology_of_subsingleton_singularCohomology
/--
info: 'TopComb.Volovikov.isZero_singularHomology_of_subsingleton_singularCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.isZero_singularHomology_of_subsingleton_singularCohomology

#check TopComb.Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one
/--
info: 'TopComb.Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one

#check TopComb.Volovikov.pathConnectedSpace_of_finrank_singularCohomology_zero_eq_one
/--
info: 'TopComb.Volovikov.pathConnectedSpace_of_finrank_singularCohomology_zero_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.pathConnectedSpace_of_finrank_singularCohomology_zero_eq_one

#check TopComb.Volovikov.isZero_reducedSingularHomology_zero_iff_pathConnectedSpace
/--
info: 'TopComb.Volovikov.isZero_reducedSingularHomology_zero_iff_pathConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.isZero_reducedSingularHomology_zero_iff_pathConnectedSpace

#check TopComb.Volovikov.isZero_reducedSingularHomology_zero_iff_finrank_singularCohomology_zero_eq_one
/--
info: 'TopComb.Volovikov.isZero_reducedSingularHomology_zero_iff_finrank_singularCohomology_zero_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.isZero_reducedSingularHomology_zero_iff_finrank_singularCohomology_zero_eq_one

#check TopComb.Volovikov.isZero_reducedSingularHomology_succ_iff_subsingleton_singularCohomology
/--
info: 'TopComb.Volovikov.isZero_reducedSingularHomology_succ_iff_subsingleton_singularCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.isZero_reducedSingularHomology_succ_iff_subsingleton_singularCohomology

#check TopComb.Volovikov.isZero_reducedSingularHomology_through_iff
/--
info: 'TopComb.Volovikov.isZero_reducedSingularHomology_through_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.isZero_reducedSingularHomology_through_iff

#check TopComb.Volovikov.volovikovIndex_eq_top_of_fixedPoint
/--
info: 'TopComb.Volovikov.volovikovIndex_eq_top_of_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_eq_top_of_fixedPoint

#check TopComb.Volovikov.volovikovIndex_lt_top_of_character_cover
/--
info: 'TopComb.Volovikov.volovikovIndex_lt_top_of_character_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_lt_top_of_character_cover

#check TopComb.Volovikov.volovikovIndex_eq_top_iff_of_finitistic
/--
info: 'TopComb.Volovikov.volovikovIndex_eq_top_iff_of_finitistic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_eq_top_iff_of_finitistic

#check TopComb.Volovikov.fixedPoint_of_cohomology_vanishing
/--
info: 'TopComb.Volovikov.fixedPoint_of_cohomology_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.fixedPoint_of_cohomology_vanishing

#check TopComb.Volovikov.not_equivariant_of_finitistic_cohomologySphere
/--
info: 'TopComb.Volovikov.not_equivariant_of_finitistic_cohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.not_equivariant_of_finitistic_cohomologySphere

#check TopComb.Volovikov.not_equivariant_of_coveringDimLE_cohomologySphere
/--
info: 'TopComb.Volovikov.not_equivariant_of_coveringDimLE_cohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.not_equivariant_of_coveringDimLE_cohomologySphere

#check TopComb.Volovikov.UniversalSphereTarget

#check TopComb.Volovikov.universalSphereTarget_has_no_fixed_point
/--
info: 'TopComb.Volovikov.universalSphereTarget_has_no_fixed_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.universalSphereTarget_has_no_fixed_point

#check TopComb.Volovikov.not_compactSpace_universalSphereTarget
/--
info: 'TopComb.Volovikov.not_compactSpace_universalSphereTarget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.not_compactSpace_universalSphereTarget

#check TopComb.Volovikov.exists_equivariant_map_to_universalSphereTarget
/--
info: 'TopComb.Volovikov.exists_equivariant_map_to_universalSphereTarget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_equivariant_map_to_universalSphereTarget

#check TopComb.Volovikov.isZero_reducedSingularHomology_universalGSpace
/--
info: 'TopComb.Volovikov.isZero_reducedSingularHomology_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.isZero_reducedSingularHomology_universalGSpace

#check TopComb.Volovikov.universalSphereTarget_singularCohomology
/--
info: 'TopComb.Volovikov.universalSphereTarget_singularCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.universalSphereTarget_singularCohomology

#check TopComb.Volovikov.cohomologySphere_counterexample
/--
info: 'TopComb.Volovikov.cohomologySphere_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.cohomologySphere_counterexample

#check TopComb.Volovikov.nonempty_iso_trivial_of_finrank_eq_one
/--
info: 'TopComb.Volovikov.nonempty_iso_trivial_of_finrank_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.nonempty_iso_trivial_of_finrank_eq_one

#check TopComb.Volovikov.nonempty_iso_trivial_homology_singularChainsRep_of_isCohomologySphere
/--
info: 'TopComb.Volovikov.nonempty_iso_trivial_homology_singularChainsRep_of_isCohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.nonempty_iso_trivial_homology_singularChainsRep_of_isCohomologySphere

#check TopComb.Volovikov.exists_chainLift_of_reflects_coboundaries
/--
info: 'TopComb.Volovikov.exists_chainLift_of_reflects_coboundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_chainLift_of_reflects_coboundaries

#check TopComb.Volovikov.exists_primaryHomotopy_factorization
/--
info: 'TopComb.Volovikov.exists_primaryHomotopy_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_primaryHomotopy_factorization

#check TopComb.Volovikov.exists_partial_chainLift_at
/--
info: 'TopComb.Volovikov.exists_partial_chainLift_at' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_partial_chainLift_at

#check TopComb.Volovikov.exists_chainLift_of_primary_correction
/--
info: 'TopComb.Volovikov.exists_chainLift_of_primary_correction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_chainLift_of_primary_correction

#check TopComb.Volovikov.primaryCycle
/--
info: 'TopComb.Volovikov.primaryCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.primaryCycle

#check TopComb.Volovikov.primaryCycle_iCycles
/--
info: 'TopComb.Volovikov.primaryCycle_iCycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.primaryCycle_iCycles

#check TopComb.Volovikov.d_primaryCycle
/--
info: 'TopComb.Volovikov.d_primaryCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.d_primaryCycle

#check TopComb.Volovikov.primaryObstruction_cocycle
/--
info: 'TopComb.Volovikov.primaryObstruction_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.primaryObstruction_cocycle

#check TopComb.Volovikov.exists_primary_correction
/--
info: 'TopComb.Volovikov.exists_primary_correction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_primary_correction

#check TopComb.Volovikov.exists_chainMap_comp_eq_of_projective_of_truncated_exact
/--
info: 'TopComb.Volovikov.exists_chainMap_comp_eq_of_projective_of_truncated_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_chainMap_comp_eq_of_projective_of_truncated_exact

#check TopComb.Volovikov.exists_chainMap_comp_eq_of_projective_of_truncated_quasiIso
/--
info: 'TopComb.Volovikov.exists_chainMap_comp_eq_of_projective_of_truncated_quasiIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_chainMap_comp_eq_of_projective_of_truncated_quasiIso

#check TopComb.Volovikov.epi_singularHomologyMap_of_isZero_fiber
/--
info: 'TopComb.Volovikov.epi_singularHomologyMap_of_isZero_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.epi_singularHomologyMap_of_isZero_fiber

#check TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isZero_positiveHomology
/--
info: 'TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isZero_positiveHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isZero_positiveHomology

#check TopComb.Volovikov.le_volovikovIndex_of_isZero_positiveHomology
/--
info: 'TopComb.Volovikov.le_volovikovIndex_of_isZero_positiveHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.le_volovikovIndex_of_isZero_positiveHomology

#check TopComb.Volovikov.fiberDegree

#check TopComb.Volovikov.isZero_serrePage_off_rows
/--
info: 'TopComb.Volovikov.isZero_serrePage_off_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.isZero_serrePage_off_rows

#check TopComb.Volovikov.serre_d_ne_zero_imp_transgression
/--
info: 'TopComb.Volovikov.serre_d_ne_zero_imp_transgression' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.serre_d_ne_zero_imp_transgression

#check TopComb.Volovikov.pageXIsoOfZeroDifferentials
/--
info: 'TopComb.Volovikov.pageXIsoOfZeroDifferentials' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.pageXIsoOfZeroDifferentials

#check TopComb.Volovikov.serreSecondPageIsoTransgression
/--
info: 'TopComb.Volovikov.serreSecondPageIsoTransgression' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.serreSecondPageIsoTransgression

#check TopComb.Volovikov.serreAfterTransgressionIsoGraded
/--
info: 'TopComb.Volovikov.serreAfterTransgressionIsoGraded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.serreAfterTransgressionIsoGraded

#check TopComb.Volovikov.serreSecondPageIsoGradedOfTransgressionZero
/--
info: 'TopComb.Volovikov.serreSecondPageIsoGradedOfTransgressionZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.serreSecondPageIsoGradedOfTransgressionZero

#check TopComb.Volovikov.volovikovIndex_eq_top_of_injective_sphere
/--
info: 'TopComb.Volovikov.volovikovIndex_eq_top_of_injective_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_eq_top_of_injective_sphere

#check TopComb.Volovikov.volovikovIndex_cohomologySphere_dichotomy
/--
info: 'TopComb.Volovikov.volovikovIndex_cohomologySphere_dichotomy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_cohomologySphere_dichotomy

#check TopComb.Volovikov.volovikovIndex_cohomologySphere
/--
info: 'TopComb.Volovikov.volovikovIndex_cohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_cohomologySphere

#check TopComb.Volovikov.exists_borelPull_eq_zero_of_cohomologySphere
/--
info: 'TopComb.Volovikov.exists_borelPull_eq_zero_of_cohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_borelPull_eq_zero_of_cohomologySphere

#check TopComb.Volovikov.not_equivariant_of_index_le_of_acyclicThrough
/--
info: 'TopComb.Volovikov.not_equivariant_of_index_le_of_acyclicThrough' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.not_equivariant_of_index_le_of_acyclicThrough

#check TopComb.Volovikov.volovikovIndex_zeroSphere
/--
info: 'TopComb.Volovikov.volovikovIndex_zeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_zeroSphere
