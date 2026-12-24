module

import TopComb.CircleFixedSpheres.FixedPairs
import TopComb.CircleFixedSpheres.FixedSpheres
import TopComb.CircleFixedSpheres.FreeOrbits
import TopComb.CircleFixedSpheres.GysinRanks
import TopComb.CircleFixedSpheres.PairGysin
import TopComb.CircleSerreCollapse.CircleTower
import TopComb.CircleSerreCollapse.JoinStages
import TopComb.IntegralCohomologySpheres.CellularToSingular
import TopComb.IntegralCohomologySpheres.CochainClasses
import TopComb.IntegralCohomologySpheres.ComplexTransgression
import TopComb.IntegralCohomologySpheres.HomologyOfCohomologySpheres
import TopComb.IntegralCohomologySpheres.PartialHomotopies
import TopComb.IntegralCohomologySpheres.RationalCharacters
import TopComb.IntegralCohomologySpheres.RelativeTransgression
import TopComb.IntegralCohomologySpheres.SphereTransgression
import TopComb.IntegralCohomologySpheres.TransgressionUnique

/-!
# Axiom audit: circle actions on cohomology spheres and Euler classes

Declarations of `TopComb/CircleFixedSpheres`, `TopComb/CircleSerreCollapse` and
`TopComb/IntegralCohomologySpheres`.
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `FixedPairs` -/

/--
info: 'TopComb.CirclePairs.pairSpecialization_eq_zero_iff_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairSpecialization_eq_zero_iff_shift

/--
info: 'TopComb.CirclePairs.bijective_fixedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.bijective_fixedPair

/--
info: 'TopComb.CirclePairs.finrank_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.finrank_fixed_eq

/--
info: 'TopComb.CirclePairs.finrank_fixed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.finrank_fixed_le

/--
info: 'TopComb.CirclePairs.finrank_fixed_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.finrank_fixed_eq_iff

/-! ### `FixedSpheres` -/

/--
info: 'TopComb.CircleEuler.exists_isSphere_of_finrank_eq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exists_isSphere_of_finrank_eq_two

/--
info: 'TopComb.CircleEuler.IsSphere.eq_of_reduced_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.eq_of_reduced_ne_zero

/--
info: 'TopComb.CircleEuler.nonempty_of_reduced_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.nonempty_of_reduced_ne_zero

/--
info: 'TopComb.CircleEuler.IsSphere.sum_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.sum_finrank

/--
info: 'TopComb.CircleEuler.IsSphere.finrank_fixedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.finrank_fixedSet

/--
info: 'TopComb.CircleEuler.isEmpty_or_sphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.isEmpty_or_sphereAction

/--
info: 'TopComb.CircleEuler.isEmpty_or_sphereAction_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.isEmpty_or_sphereAction_of_complex

/--
info: 'TopComb.CircleEuler.sphereAction_of_complex_of_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.sphereAction_of_complex_of_ne_zero

/-! ### `FreeOrbits` -/

/--
info: 'TopComb.CircleFree.orbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.orbitProj

/--
info: 'TopComb.CircleFree.bijective_orbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.bijective_orbitProj

/--
info: 'TopComb.CircleFree.eq_one_of_smul_prod_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.eq_one_of_smul_prod_eq

/--
info: 'TopComb.CircleFree.prodSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.prodSphere

/--
info: 'TopComb.CircleFree.bijective_sphereOrbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.bijective_sphereOrbitProj

/--
info: 'TopComb.CircleFree.toCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.toCircle

/--
info: 'TopComb.CircleFree.toCircle_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.toCircle_smul

/--
info: 'TopComb.CircleFree.unitOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.unitOrbits

/--
info: 'TopComb.CircleFree.unitOrbits_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.unitOrbits_mk

/--
info: 'TopComb.CircleFree.unitOrbits_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.unitOrbits_mem_iff

/--
info: 'TopComb.CircleFree.unitOrbitsPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.unitOrbitsPair

/--
info: 'TopComb.CircleFree.bijective_unitOrbitsPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleFree.bijective_unitOrbitsPair

/-! ### `GysinRanks` -/

/--
info: 'TopComb.GysinRanks.finrank_of_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.finrank_of_exact

/--
info: 'TopComb.GysinRanks.finrank_add_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.finrank_add_sum

/--
info: 'TopComb.GysinRanks.surjective_iff_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.surjective_iff_eq_zero

/--
info: 'TopComb.GysinRanks.surjective_iff_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.surjective_iff_injective

/--
info: 'TopComb.GysinRanks.parity_add_parity_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.parity_add_parity_succ

/--
info: 'TopComb.GysinRanks.finrank_add_succ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.finrank_add_succ_le

/--
info: 'TopComb.GysinRanks.eq_zero_of_finrank_add_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.eq_zero_of_finrank_add_succ

/--
info: 'TopComb.GysinRanks.tfae' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.tfae

/--
info: 'TopComb.GysinRanks.shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.shift

/--
info: 'TopComb.GysinRanks.shift_lof' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.shift_lof

/--
info: 'TopComb.GysinRanks.shift_apply_add_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.shift_apply_add_two

/--
info: 'TopComb.GysinRanks.shift_apply_lt_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.shift_apply_lt_two

/--
info: 'TopComb.GysinRanks.injective_specialization_lof' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.injective_specialization_lof

/--
info: 'TopComb.GysinRanks.exists_specialization_lof_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.exists_specialization_lof_eq

/--
info: 'TopComb.GysinRanks.bijective_specialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.bijective_specialization

/--
info: 'TopComb.GysinRanks.finrank_specialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinRanks.finrank_specialization

/-! ### `PairGysin` -/

/--
info: 'TopComb.CirclePairs.range_borel_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.range_borel_map

/--
info: 'TopComb.CirclePairs.exists_isIso_ofSubset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.exists_isIso_ofSubset

/--
info: 'TopComb.CirclePairs.toOrbitPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.toOrbitPair

/--
info: 'TopComb.CirclePairs.toOrbitPair_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.toOrbitPair_fst

/--
info: 'TopComb.CirclePairs.bijective_rel_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.bijective_rel_of_isIso

/--
info: 'TopComb.CirclePairs.nonempty_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.nonempty_join

/--
info: 'TopComb.CirclePairs.fiberIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.fiberIncl

/--
info: 'TopComb.CirclePairs.fiberIncl_fst_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.fiberIncl_fst_apply

/--
info: 'TopComb.CirclePairs.fiberPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.fiberPull

/--
info: 'TopComb.CirclePairs.pairChern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.pairChern

/--
info: 'TopComb.CirclePairs.chernMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.chernMul

/--
info: 'TopComb.CirclePairs.chern_smul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.chern_smul_of

/--
info: 'TopComb.CirclePairs.chern_smul_eq_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.chern_smul_eq_shift

/--
info: 'TopComb.CirclePairs.rel_toOrbitPair_mulT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.rel_toOrbitPair_mulT

/--
info: 'TopComb.CirclePairs.exists_fiber_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.exists_fiber_gysin

/--
info: 'TopComb.CirclePairs.bijective_chernMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.bijective_chernMul

/--
info: 'TopComb.CirclePairs.surjective_fiberPull_iff_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.surjective_fiberPull_iff_injective

/--
info: 'TopComb.CirclePairs.finrank_total_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.finrank_total_eq_sum

/--
info: 'TopComb.CirclePairs.finrank_borel_add_succ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.finrank_borel_add_succ_le

/--
info: 'TopComb.CirclePairs.surjective_fiberPull_of_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.surjective_fiberPull_of_finrank

/--
info: 'TopComb.CirclePairs.tfae_surjective_fiberPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.tfae_surjective_fiberPull

/--
info: 'TopComb.CirclePairs.forall_finrank_borel_eq_total_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairs.forall_finrank_borel_eq_total_iff

/-! ### `CircleTower` -/

/--
info: 'TopComb.exists_isIso_overPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isIso_overPair

/--
info: 'TopComb.exists_toOverPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_toOverPair

/--
info: 'TopComb.circleBaseHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleBaseHom

/--
info: 'TopComb.circlePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePart

/--
info: 'TopComb.circlePartIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePartIncl

/--
info: 'TopComb.circleTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleTower

/--
info: 'TopComb.baseProj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProj_mk

/--
info: 'TopComb.stagePairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stagePairMap

/--
info: 'TopComb.exists_isIso_circlePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isIso_circlePart

/--
info: 'TopComb.surjective_circlePartIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_circlePartIncl

/--
info: 'TopComb.exists_fiberOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fiberOver

/--
info: 'TopComb.isIso_fiberOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_fiberOver

/--
info: 'TopComb.nonempty_stage_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_stage_one

/--
info: 'TopComb.injective_borelOperator_of_chernMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_borelOperator_of_chernMul

/--
info: 'TopComb.degenerates_circleTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degenerates_circleTower

/--
info: 'TopComb.surjective_fiberPull_of_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_fiberPull_of_columnDegenerates

/--
info: 'TopComb.surjective_fiberPull_iff_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_fiberPull_iff_columnDegenerates

/--
info: 'TopComb.surjective_fiberPull_iff_degenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_fiberPull_iff_degenerates

/-! ### `JoinStages` -/

/--
info: 'TopComb.CircleStages.isClosedEmbedding_onOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.isClosedEmbedding_onOrbits

/--
info: 'TopComb.CircleStages.stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.stage

/--
info: 'TopComb.CircleStages.Sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.Sphere

/--
info: 'TopComb.CircleStages.coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.coord

/--
info: 'TopComb.CircleStages.coord_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.coord_of_lt

/--
info: 'TopComb.CircleStages.coord_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.coord_of_le

/--
info: 'TopComb.CircleStages.hasSum_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.hasSum_coord

/--
info: 'TopComb.CircleStages.coord_ne_zero_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.coord_ne_zero_of_pos

/--
info: 'TopComb.CircleStages.stageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.stageMap

/--
info: 'TopComb.CircleStages.weight_stageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.weight_stageMap

/--
info: 'TopComb.CircleStages.label_stageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.label_stageMap

/--
info: 'TopComb.CircleStages.stageMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.stageMap_smul

/--
info: 'TopComb.CircleStages.injective_stageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.injective_stageMap

/--
info: 'TopComb.CircleStages.isClosedEmbedding_stageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.isClosedEmbedding_stageMap

/--
info: 'TopComb.CircleStages.range_stageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.range_stageMap

/--
info: 'TopComb.CircleStages.exists_smul_eq_of_mem_stage_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.exists_smul_eq_of_mem_stage_one

/--
info: 'TopComb.CircleStages.eq_one_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.eq_one_of_smul_eq

/--
info: 'TopComb.CircleStages.skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.skeleton

/--
info: 'TopComb.CircleStages.mk_mem_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.mk_mem_skeleton

/--
info: 'TopComb.CircleStages.monotone_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.monotone_skeleton

/--
info: 'TopComb.CircleStages.skeleton_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.skeleton_eq_empty

/--
info: 'TopComb.CircleStages.mk_mem_skeleton_iff_stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.mk_mem_skeleton_iff_stage

/--
info: 'TopComb.CircleStages.skeleton_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.skeleton_one

/--
info: 'TopComb.CircleStages.projectiveMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.projectiveMap

/--
info: 'TopComb.CircleStages.isClosedEmbedding_projectiveMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleStages.isClosedEmbedding_projectiveMap

/-! ### `CellularToSingular` -/

/--
info: 'TopComb.CellularToSingular.map_homologyπ_mapHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.map_homologyπ_mapHomologyIso

/--
info: 'TopComb.CellularToSingular.isCycleOfClass_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.isCycleOfClass_forget

/--
info: 'TopComb.CellularToSingular.toUniv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.toUniv

/--
info: 'TopComb.CellularToSingular.toPairChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.toPairChains

/--
info: 'TopComb.CellularToSingular.toPairChains_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.toPairChains_smul

/--
info: 'TopComb.CellularToSingular.toSingularRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.toSingularRep

/--
info: 'TopComb.CellularToSingular.toSingularRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.toSingularRep_apply

/--
info: 'TopComb.CellularToSingular.equivariantComparison_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.equivariantComparison_apply

/--
info: 'TopComb.CellularToSingular.exists_singularToCellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellularToSingular.exists_singularToCellular

/-! ### `CochainClasses` -/

/--
info: 'TopComb.CochainClasses.cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.cls

/--
info: 'TopComb.CochainClasses.iCycles_cyclesMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.iCycles_cyclesMk

/--
info: 'TopComb.CochainClasses.cyclesMk_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.cyclesMk_unique

/--
info: 'TopComb.CochainClasses.cls_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.cls_surjective

/--
info: 'TopComb.CochainClasses.cls_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.cls_eq_zero_iff

/--
info: 'TopComb.CochainClasses.cls_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.cls_congr

/--
info: 'TopComb.CochainClasses.cls_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.cls_add

/--
info: 'TopComb.CochainClasses.cls_add_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.cls_add_d

/--
info: 'TopComb.CochainClasses.map_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.map_cls

/--
info: 'TopComb.CochainClasses.kronecker_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.kronecker_cls

/--
info: 'TopComb.CochainClasses.cochain_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.cochain_ext

/--
info: 'TopComb.CochainClasses.exists_descend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.exists_descend

/--
info: 'TopComb.CochainClasses.exists_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.exists_pullback

/--
info: 'TopComb.CochainClasses.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.proj

/--
info: 'TopComb.CochainClasses.chainResolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.chainResolution

/--
info: 'TopComb.CochainClasses.classifying_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainClasses.classifying_cls

/-! ### `ComplexTransgression` -/

/--
info: 'TopComb.ComplexTransgression.augment_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexTransgression.augment_eq

/--
info: 'TopComb.ComplexTransgression.exactBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexTransgression.exactBelow

/--
info: 'TopComb.ComplexTransgression.orient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexTransgression.orient

/--
info: 'TopComb.ComplexTransgression.exists_cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexTransgression.exists_cochain

/--
info: 'TopComb.ComplexTransgression.exists_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexTransgression.exists_coboundary

/-! ### `HomologyOfCohomologySpheres` -/

/--
info: 'TopComb.IntegralCohomologySpheres.Q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.Q

/--
info: 'TopComb.IntegralCohomologySpheres.T' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.T

/--
info: 'TopComb.IntegralCohomologySpheres.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.incl

/--
info: 'TopComb.IntegralCohomologySpheres.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.proj

/--
info: 'TopComb.IntegralCohomologySpheres.incl_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.incl_apply

/--
info: 'TopComb.IntegralCohomologySpheres.proj_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.proj_apply

/--
info: 'TopComb.IntegralCohomologySpheres.coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.coefficients

/--
info: 'TopComb.IntegralCohomologySpheres.coefficients_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.coefficients_exact

/--
info: 'TopComb.IntegralCohomologySpheres.Separated' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.Separated

/--
info: 'TopComb.IntegralCohomologySpheres.Separated.of_subsingleton' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.Separated.of_subsingleton

/--
info: 'TopComb.IntegralCohomologySpheres.Separated.of_equiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.Separated.of_equiv

/--
info: 'TopComb.IntegralCohomologySpheres.homOf' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.homOf

/--
info: 'TopComb.IntegralCohomologySpheres.homOf_apply' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.homOf_apply

/--
info: 'TopComb.IntegralCohomologySpheres.bockstein_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.bockstein_eq_zero

/--
info: 'TopComb.IntegralCohomologySpheres.lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.lifts

/--
info: 'TopComb.IntegralCohomologySpheres.bijective_kronecker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.bijective_kronecker

/--
info: 'TopComb.IntegralCohomologySpheres.evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.evaluation

/--
info: 'TopComb.IntegralCohomologySpheres.subsingleton_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.subsingleton_homology

/--
info: 'TopComb.IntegralCohomologySpheres.nonempty_homology_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.nonempty_homology_equiv

/--
info: 'TopComb.IntegralCohomologySpheres.separated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.separated

/--
info: 'TopComb.IntegralCohomologySpheres.finite_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.finite_homology

/--
info: 'TopComb.IntegralCohomologySpheres.homologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntegralCohomologySpheres.homologySphere

/-! ### `PartialHomotopies` -/

/--
info: 'TopComb.PartialHomotopies.ExactBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialHomotopies.ExactBelow

/--
info: 'TopComb.PartialHomotopies.ExactBelow.exists_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialHomotopies.ExactBelow.exists_boundary

/--
info: 'TopComb.PartialHomotopies.ExactBelow.exists_boundary_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialHomotopies.ExactBelow.exists_boundary_zero

/--
info: 'TopComb.PartialHomotopies.exists_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialHomotopies.exists_lift

/--
info: 'TopComb.PartialHomotopies.exists_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartialHomotopies.exists_homotopy

/-! ### `RationalCharacters` -/

/--
info: 'TopComb.RationalCharacters.RatCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.RatCircle

/--
info: 'TopComb.RationalCharacters.coe_eq_zero_iff_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.coe_eq_zero_iff_int

/--
info: 'TopComb.RationalCharacters.Lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.Lifts

/--
info: 'TopComb.RationalCharacters.int_eq_zero_of_forall_pow_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.int_eq_zero_of_forall_pow_dvd

/--
info: 'TopComb.RationalCharacters.hom_int_eq_zero_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.hom_int_eq_zero_of_bijective

/--
info: 'TopComb.RationalCharacters.torsionPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.torsionPart

/--
info: 'TopComb.RationalCharacters.bijective_torsionPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.bijective_torsionPart

/--
info: 'TopComb.RationalCharacters.oddSubmonoid' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.oddSubmonoid

/--
info: 'TopComb.RationalCharacters.exists_nsmul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.exists_nsmul_eq_zero

/--
info: 'TopComb.RationalCharacters.isCompl_torsionPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.isCompl_torsionPart

/--
info: 'TopComb.RationalCharacters.eq_zero_of_hom_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.eq_zero_of_hom_int

/--
info: 'TopComb.RationalCharacters.exists_hom_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.exists_hom_int

/--
info: 'TopComb.RationalCharacters.exists_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.exists_character

/--
info: 'TopComb.RationalCharacters.eq_zero_of_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.eq_zero_of_nsmul

/--
info: 'TopComb.RationalCharacters.subsingleton_of_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.subsingleton_of_lifts

/--
info: 'TopComb.RationalCharacters.nonempty_equiv_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RationalCharacters.nonempty_equiv_int

/-! ### `RelativeTransgression` -/

/--
info: 'TopComb.SphereTransgression.exists_d_eq_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.exists_d_eq_of_zero

/--
info: 'TopComb.SphereTransgression.isCycleOfClass_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.isCycleOfClass_d

/--
info: 'TopComb.SphereTransgression.isCycleOfClass_sub_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.isCycleOfClass_sub_d

/--
info: 'TopComb.SphereTransgression.isCycleOfClass_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.isCycleOfClass_δ

/--
info: 'TopComb.SphereTransgression.isCycleOfClass_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.isCycleOfClass_cls

/--
info: 'TopComb.SphereTransgression.kronecker_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.kronecker_eq

/--
info: 'TopComb.SphereTransgression.exists_boundary_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.exists_boundary_contractible

/--
info: 'TopComb.SphereTransgression.transgresses_of_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.transgresses_of_slice

/--
info: 'TopComb.SphereTransgression.basePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.basePair

/--
info: 'TopComb.SphereTransgression.fibrePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.fibrePair

/--
info: 'TopComb.SphereTransgression.pairProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.pairProjection

/--
info: 'TopComb.SphereTransgression.toFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.toFibre

/--
info: 'TopComb.SphereTransgression.toFibre_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.toFibre_map

/--
info: 'TopComb.SphereTransgression.exists_constant_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.exists_constant_boundary

/--
info: 'TopComb.SphereTransgression.transgresses_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.transgresses_iff

/--
info: 'TopComb.SphereTransgression.eq_baseEuler_iff_relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.eq_baseEuler_iff_relative

/-! ### `SphereTransgression` -/

/--
info: 'TopComb.SphereTransgression.exists_class_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.exists_class_zero

/--
info: 'TopComb.SphereTransgression.map_comp_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.map_comp_apply

/--
info: 'TopComb.SphereTransgression.map_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.map_d_apply

/--
info: 'TopComb.SphereTransgression.rep_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.rep_d_apply

/--
info: 'TopComb.SphereTransgression.leftRegular_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.leftRegular_ext

/--
info: 'TopComb.SphereTransgression.leftRegularHom_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.leftRegularHom_one

/--
info: 'TopComb.SphereTransgression.leftRegularHom_comp_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.leftRegularHom_comp_one

/--
info: 'TopComb.SphereTransgression.leftRegularHom_comp_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.leftRegularHom_comp_ext

/--
info: 'TopComb.SphereTransgression.apply_of_eq_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.apply_of_eq_sub

/--
info: 'TopComb.SphereTransgression.secondProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.secondProjection

/--
info: 'TopComb.SphereTransgression.firstProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.firstProjection

/--
info: 'TopComb.SphereTransgression.augment_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.augment_apply

/--
info: 'TopComb.SphereTransgression.orient_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.orient_apply

/--
info: 'TopComb.SphereTransgression.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.total

/--
info: 'TopComb.SphereTransgression.base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.base

/--
info: 'TopComb.SphereTransgression.slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.slice

/--
info: 'TopComb.SphereTransgression.fibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.fibre

/--
info: 'TopComb.SphereTransgression.const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.const

/--
info: 'TopComb.SphereTransgression.first' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.first

/--
info: 'TopComb.SphereTransgression.total_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.total_base

/--
info: 'TopComb.SphereTransgression.firstProjection_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.firstProjection_apply

/--
info: 'TopComb.SphereTransgression.secondProjection_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.secondProjection_apply

/--
info: 'TopComb.SphereTransgression.second_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.second_slice

/--
info: 'TopComb.SphereTransgression.slice_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.slice_d

/--
info: 'TopComb.SphereTransgression.slice_first' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.slice_first

/--
info: 'TopComb.SphereTransgression.Transgresses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.Transgresses

/--
info: 'TopComb.SphereTransgression.toBase_tateClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.toBase_tateClass_eq

/--
info: 'TopComb.SphereTransgression.value_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.value_slice

/--
info: 'TopComb.SphereTransgression.exists_cochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.exists_cochains

/-! ### `TransgressionUnique` -/

/--
info: 'TopComb.SphereTransgression.exists_d_eq_of_class_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.exists_d_eq_of_class_zero

/--
info: 'TopComb.SphereTransgression.exists_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.exists_boundary

/--
info: 'TopComb.SphereTransgression.Transgresses.value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.Transgresses.value

/--
info: 'TopComb.SphereTransgression.first_augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.first_augmentation

/--
info: 'TopComb.SphereTransgression.augmentation_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.augmentation_exact

/--
info: 'TopComb.SphereTransgression.comp_eq_of_transgresses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.comp_eq_of_transgresses

/--
info: 'TopComb.SphereTransgression.cls_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.cls_eq_zero

/--
info: 'TopComb.SphereTransgression.cls_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.cls_unique

/--
info: 'TopComb.SphereTransgression.eq_baseEuler_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.eq_baseEuler_iff

/--
info: 'TopComb.SphereTransgression.baseEuler_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTransgression.baseEuler_eq
