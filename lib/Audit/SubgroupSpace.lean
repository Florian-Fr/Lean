module

import TopComb.TransformationGroups.SubgroupSpace.BiinvariantMetric
import TopComb.TransformationGroups.SubgroupSpace.Comparison
import TopComb.TransformationGroups.SubgroupSpace.FiniteLimits
import TopComb.TransformationGroups.SubgroupSpace.FixedPoints
import TopComb.TransformationGroups.SubgroupSpace.HausdorffMetric

/-! The space of closed subgroups of a compact group and the space of conjugacy classes, tom Dieck,
*Transformation Groups*, Section IV.3: each `#print axioms` is guarded to list at most Lean's three
standard axioms. -/

#check @TopComb.NonemptyCloseds
/--
info: 'TopComb.NonemptyCloseds' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds

#check @TopComb.NonemptyCloseds.bijective_ofNonemptyCompacts
/--
info: 'TopComb.NonemptyCloseds.bijective_ofNonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.bijective_ofNonemptyCompacts

#check @TopComb.NonemptyCloseds.dist_eq
/--
info: 'TopComb.NonemptyCloseds.dist_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.dist_eq

#check @TopComb.NonemptyCloseds.edist_eq
/--
info: 'TopComb.NonemptyCloseds.edist_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.edist_eq

#check @TopComb.NonemptyCloseds.eq_iInter_closure_iUnion
/--
info: 'TopComb.NonemptyCloseds.eq_iInter_closure_iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.eq_iInter_closure_iUnion

#check @TopComb.NonemptyCloseds.isClosed
/--
info: 'TopComb.NonemptyCloseds.isClosed' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.isClosed

#check @TopComb.NonemptyCloseds.isClosedEmbedding_val
/--
info: 'TopComb.NonemptyCloseds.isClosedEmbedding_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.isClosedEmbedding_val

#check @TopComb.NonemptyCloseds.isometry_ofNonemptyCompacts
/--
info: 'TopComb.NonemptyCloseds.isometry_ofNonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.isometry_ofNonemptyCompacts

#check @TopComb.NonemptyCloseds.nonempty
/--
info: 'TopComb.NonemptyCloseds.nonempty' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.nonempty

#check @TopComb.NonemptyCloseds.ofNonemptyCompacts
/--
info: 'TopComb.NonemptyCloseds.ofNonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.ofNonemptyCompacts

#check @TopComb.NonemptyCloseds.tendsto_iff_forall_exists_dist_lt
/--
info: 'TopComb.NonemptyCloseds.tendsto_iff_forall_exists_dist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonemptyCloseds.tendsto_iff_forall_exists_dist_lt

#check @TopComb.SubgroupClassSpace
/--
info: 'TopComb.SubgroupClassSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace

#check @TopComb.SubgroupClassSpace.continuous_mk
/--
info: 'TopComb.SubgroupClassSpace.continuous_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.continuous_mk

#check @TopComb.SubgroupClassSpace.equivClosedOrbitType
/--
info: 'TopComb.SubgroupClassSpace.equivClosedOrbitType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.equivClosedOrbitType

#check @TopComb.SubgroupClassSpace.equivClosedOrbitType_mk
/--
info: 'TopComb.SubgroupClassSpace.equivClosedOrbitType_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.equivClosedOrbitType_mk

#check @TopComb.SubgroupClassSpace.eventually_exists_fixedPoints_eq
/--
info: 'TopComb.SubgroupClassSpace.eventually_exists_fixedPoints_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.eventually_exists_fixedPoints_eq

#check @TopComb.SubgroupClassSpace.eventually_exists_le
/--
info: 'TopComb.SubgroupClassSpace.eventually_exists_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.eventually_exists_le

#check @TopComb.SubgroupClassSpace.exists_tendsto_le
/--
info: 'TopComb.SubgroupClassSpace.exists_tendsto_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.exists_tendsto_le

#check @TopComb.SubgroupClassSpace.ind
/--
info: 'TopComb.SubgroupClassSpace.ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.ind

#check @TopComb.SubgroupClassSpace.isOpenQuotientMap_mk
/--
info: 'TopComb.SubgroupClassSpace.isOpenQuotientMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.isOpenQuotientMap_mk

#check @TopComb.SubgroupClassSpace.mk
/--
info: 'TopComb.SubgroupClassSpace.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.mk

#check @TopComb.SubgroupClassSpace.mk_eq_mk_iff
/--
info: 'TopComb.SubgroupClassSpace.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.mk_eq_mk_iff

#check @TopComb.SubgroupClassSpace.mk_smul
/--
info: 'TopComb.SubgroupClassSpace.mk_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.mk_smul

#check @TopComb.SubgroupClassSpace.mk_surjective
/--
info: 'TopComb.SubgroupClassSpace.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.mk_surjective

#check @TopComb.SubgroupClassSpace.toOrbitType
/--
info: 'TopComb.SubgroupClassSpace.toOrbitType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.toOrbitType

#check @TopComb.SubgroupClassSpace.toOrbitType_injective
/--
info: 'TopComb.SubgroupClassSpace.toOrbitType_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.toOrbitType_injective

#check @TopComb.SubgroupClassSpace.toOrbitType_mk
/--
info: 'TopComb.SubgroupClassSpace.toOrbitType_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.toOrbitType_mk

#check @TopComb.SubgroupClassSpace.toOrbitType_mk_le_mk_iff
/--
info: 'TopComb.SubgroupClassSpace.toOrbitType_mk_le_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.toOrbitType_mk_le_mk_iff

#check @TopComb.SubgroupSpace
/--
info: 'TopComb.SubgroupSpace' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace

#check @TopComb.SubgroupSpace.continuousSMul
/--
info: 'TopComb.SubgroupSpace.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.continuousSMul

#check @TopComb.SubgroupSpace.continuous_toNonemptyCompacts
/--
info: 'TopComb.SubgroupSpace.continuous_toNonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.continuous_toNonemptyCompacts

#check @TopComb.SubgroupSpace.eventually_exists_smul_le
/--
info: 'TopComb.SubgroupSpace.eventually_exists_smul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.eventually_exists_smul_le

#check @TopComb.SubgroupSpace.exists_isOpen_mul_inv_mem
/--
info: 'TopComb.SubgroupSpace.exists_isOpen_mul_inv_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.exists_isOpen_mul_inv_mem

#check @TopComb.SubgroupSpace.exists_tendsto_one_smul_le
/--
info: 'TopComb.SubgroupSpace.exists_tendsto_one_smul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.exists_tendsto_one_smul_le

#check @TopComb.SubgroupSpace.ext
/--
info: 'TopComb.SubgroupSpace.ext' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.ext

#check @TopComb.SubgroupSpace.hasBasis_nhds
/--
info: 'TopComb.SubgroupSpace.hasBasis_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.hasBasis_nhds

#check @TopComb.SubgroupSpace.isClosed
/--
info: 'TopComb.SubgroupSpace.isClosed' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.isClosed

#check @TopComb.SubgroupSpace.isClosedEmbedding_toNonemptyCompacts
/--
info: 'TopComb.SubgroupSpace.isClosedEmbedding_toNonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.isClosedEmbedding_toNonemptyCompacts

#check @TopComb.SubgroupSpace.isClosed_setOf_exists_smul_le
/--
info: 'TopComb.SubgroupSpace.isClosed_setOf_exists_smul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.isClosed_setOf_exists_smul_le

#check @TopComb.SubgroupSpace.isClosed_setOf_le
/--
info: 'TopComb.SubgroupSpace.isClosed_setOf_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.isClosed_setOf_le

#check @TopComb.SubgroupSpace.isEmbedding_toNonemptyCompacts
/--
info: 'TopComb.SubgroupSpace.isEmbedding_toNonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.isEmbedding_toNonemptyCompacts

#check @TopComb.SubgroupSpace.mem_smul_iff
/--
info: 'TopComb.SubgroupSpace.mem_smul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.mem_smul_iff

#check @TopComb.SubgroupSpace.mem_top
/--
info: 'TopComb.SubgroupSpace.mem_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.mem_top

#check @TopComb.SubgroupSpace.mk
/--
info: 'TopComb.SubgroupSpace.mk' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.mk

#check @TopComb.SubgroupSpace.restrict
/--
info: 'TopComb.SubgroupSpace.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.restrict

#check @TopComb.SubgroupSpace.smul_le_iff
/--
info: 'TopComb.SubgroupSpace.smul_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.smul_le_iff

#check @TopComb.SubgroupSpace.smul_le_smul_iff
/--
info: 'TopComb.SubgroupSpace.smul_le_smul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.smul_le_smul_iff

#check @TopComb.SubgroupSpace.smul_mono
/--
info: 'TopComb.SubgroupSpace.smul_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.smul_mono

#check @TopComb.SubgroupSpace.smul_top
/--
info: 'TopComb.SubgroupSpace.smul_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.smul_top

#check @TopComb.SubgroupSpace.subconjugateNear
/--
info: 'TopComb.SubgroupSpace.subconjugateNear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.subconjugateNear

#check @TopComb.SubgroupSpace.tendsto_iff
/--
info: 'TopComb.SubgroupSpace.tendsto_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.tendsto_iff

#check @TopComb.SubgroupSpace.tendsto_iff_hausdorffDist
/--
info: 'TopComb.SubgroupSpace.tendsto_iff_hausdorffDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.tendsto_iff_hausdorffDist

#check @TopComb.SubgroupSpace.tendsto_restrict_top
/--
info: 'TopComb.SubgroupSpace.tendsto_restrict_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.tendsto_restrict_top

#check @TopComb.SubgroupSpace.tendsto_top_iff
/--
info: 'TopComb.SubgroupSpace.tendsto_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.tendsto_top_iff

#check @TopComb.SubgroupSpace.tendsto_top_iff_inter_nonempty
/--
info: 'TopComb.SubgroupSpace.tendsto_top_iff_inter_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.tendsto_top_iff_inter_nonempty

#check @TopComb.SubgroupSpace.tendsto_top_iff_lowerConverges
/--
info: 'TopComb.SubgroupSpace.tendsto_top_iff_lowerConverges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.tendsto_top_iff_lowerConverges

#check @TopComb.SubgroupSpace.toNonemptyCompacts
/--
info: 'TopComb.SubgroupSpace.toNonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toNonemptyCompacts

#check @TopComb.SubgroupSpace.toNonemptyCompacts_injective
/--
info: 'TopComb.SubgroupSpace.toNonemptyCompacts_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toNonemptyCompacts_injective

#check @TopComb.SubgroupSpace.toSubgroup
/--
info: 'TopComb.SubgroupSpace.toSubgroup' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toSubgroup

#check @TopComb.cosetDefect
/--
info: 'TopComb.cosetDefect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetDefect

#check @TopComb.cosetDefect_mul
/--
info: 'TopComb.cosetDefect_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetDefect_mul

#check @TopComb.cosetDefect_of_mem
/--
info: 'TopComb.cosetDefect_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetDefect_of_mem

#check @TopComb.cosetTransfer
/--
info: 'TopComb.cosetTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetTransfer

#check @TopComb.cosetTransfer_mul
/--
info: 'TopComb.cosetTransfer_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetTransfer_mul

#check @TopComb.cosetTransfer_of_mem
/--
info: 'TopComb.cosetTransfer_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetTransfer_of_mem

#check @TopComb.cosetTransfer_one
/--
info: 'TopComb.cosetTransfer_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetTransfer_one

#check @TopComb.countable_subgroupClassSpace
/--
info: 'TopComb.countable_subgroupClassSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.countable_subgroupClassSpace

#check @TopComb.eventually_exists_pow_eq_one_circle
/--
info: 'TopComb.eventually_exists_pow_eq_one_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_pow_eq_one_circle

#check @TopComb.eventually_exists_pow_eq_one_torus
/--
info: 'TopComb.eventually_exists_pow_eq_one_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_pow_eq_one_torus

#check @TopComb.eventually_fixedPoints_eq_fixedPoints
/--
info: 'TopComb.eventually_fixedPoints_eq_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_fixedPoints_eq_fixedPoints

#check @TopComb.eventually_fixedPoints_eq_of_tendsto_of_le
/--
info: 'TopComb.eventually_fixedPoints_eq_of_tendsto_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_fixedPoints_eq_of_tendsto_of_le

#check @TopComb.eventually_nhds_top_fixedPoints_eq
/--
info: 'TopComb.eventually_nhds_top_fixedPoints_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_nhds_top_fixedPoints_eq

#check @TopComb.exists_biinvariant_metricSpace
/--
info: 'TopComb.exists_biinvariant_metricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_biinvariant_metricSpace

#check @TopComb.exists_finite_tendsto_top
/--
info: 'TopComb.exists_finite_tendsto_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_tendsto_top

#check @TopComb.exists_mul_mem_torsionLift
/--
info: 'TopComb.exists_mul_mem_torsionLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mul_mem_torsionLift

#check @TopComb.exists_tendsto_of_forall_eventually_inter_nonempty
/--
info: 'TopComb.exists_tendsto_of_forall_eventually_inter_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tendsto_of_forall_eventually_inter_nonempty

#check @TopComb.finiteWeylClasses
/--
info: 'TopComb.finiteWeylClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteWeylClasses

#check @TopComb.finite_fixedPointsNormalizer
/--
info: 'TopComb.finite_fixedPointsNormalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_fixedPointsNormalizer

#check @TopComb.finite_normalizerQuotient_of_finite_fixedPointsNormalizer
/--
info: 'TopComb.finite_normalizerQuotient_of_finite_fixedPointsNormalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_normalizerQuotient_of_finite_fixedPointsNormalizer

#check @TopComb.finite_normalizerQuotient_of_map_conj_le
/--
info: 'TopComb.finite_normalizerQuotient_of_map_conj_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_normalizerQuotient_of_map_conj_le

#check @TopComb.finite_torsionLift
/--
info: 'TopComb.finite_torsionLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_torsionLift

#check @TopComb.hausdorffDist_eq_max_sSup
/--
info: 'TopComb.hausdorffDist_eq_max_sSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hausdorffDist_eq_max_sSup

#check @TopComb.isClosed_finiteWeylClasses
/--
info: 'TopComb.isClosed_finiteWeylClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_finiteWeylClasses

#check @TopComb.isClosed_setOf_finite_normalizerQuotient
/--
info: 'TopComb.isClosed_setOf_finite_normalizerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_setOf_finite_normalizerQuotient

#check @TopComb.isClosed_setOf_subgroup_nonemptyCompacts
/--
info: 'TopComb.isClosed_setOf_subgroup_nonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_setOf_subgroup_nonemptyCompacts

#check @TopComb.isFiniteDimRealLieGroup_of_isTorus
/--
info: 'TopComb.isFiniteDimRealLieGroup_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_of_isTorus

#check @TopComb.mem_finiteWeylClasses_of_le
/--
info: 'TopComb.mem_finiteWeylClasses_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_finiteWeylClasses_of_le

#check @TopComb.mem_torsionLift
/--
info: 'TopComb.mem_torsionLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_torsionLift

#check @TopComb.mem_torsionLift_iff_of_mem
/--
info: 'TopComb.mem_torsionLift_iff_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_torsionLift_iff_of_mem

#check @TopComb.mk_mem_finiteWeylClasses_iff
/--
info: 'TopComb.mk_mem_finiteWeylClasses_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_finiteWeylClasses_iff

#check @TopComb.tendsto_top_of_torsion_mem
/--
info: 'TopComb.tendsto_top_of_torsion_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_top_of_torsion_mem

#check @TopComb.torsionLift
/--
info: 'TopComb.torsionLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torsionLift

#check @TopComb.totallyDisconnectedSpace_subgroupClassSpace
/--
info: 'TopComb.totallyDisconnectedSpace_subgroupClassSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.totallyDisconnectedSpace_subgroupClassSpace
