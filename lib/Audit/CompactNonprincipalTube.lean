module

import TopComb.TransformationGroups.CompactNonprincipalTube.ConicRadialFunction
import TopComb.TransformationGroups.CompactNonprincipalTube.ConicSets
import TopComb.TransformationGroups.CompactNonprincipalTube.DistanceIntegral
import TopComb.TransformationGroups.CompactNonprincipalTube.FlatFunctions
import TopComb.TransformationGroups.CompactNonprincipalTube.IncreaseDirection
import TopComb.TransformationGroups.CompactNonprincipalTube.OrbitTypeCones
import TopComb.TransformationGroups.CompactNonprincipalTube.RadialEndPoint
import TopComb.TransformationGroups.CompactNonprincipalTube.RadialField
import TopComb.TransformationGroups.CompactNonprincipalTube.RadialFlow
import TopComb.TransformationGroups.CompactNonprincipalTube.RadialTube
import TopComb.TransformationGroups.CompactNonprincipalTube.RegularizedDistance
import TopComb.TransformationGroups.CompactNonprincipalTube.Tube

/-! # Axiom audit of the library: foliated tubes for compact Lie groups

Prints the results of `TopComb.TransformationGroups.CompactNonprincipalTube` (Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Remark 3.4: conic sets, the regularized
distance, radial functions and their gradient flow, and the foliated tubes about closed unions of
orbit types of a smooth action of a compact Lie group) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CompactNonprincipalTube.lean`. -/

-- TopComb.TransformationGroups.CompactNonprincipalTube.ConicSets

#check TopComb.CompactNonprincipalTube.blowUp
/--
info: 'TopComb.CompactNonprincipalTube.blowUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.blowUp

#check TopComb.CompactNonprincipalTube.ConicAt
/--
info: 'TopComb.CompactNonprincipalTube.ConicAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.ConicAt

#check TopComb.CompactNonprincipalTube.tendsto_of_blowUp
/--
info: 'TopComb.CompactNonprincipalTube.tendsto_of_blowUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.tendsto_of_blowUp

#check TopComb.CompactNonprincipalTube.tendsto_smul_sub_of_hasStrictFDerivAt
/--
info: 'TopComb.CompactNonprincipalTube.tendsto_smul_sub_of_hasStrictFDerivAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.tendsto_smul_sub_of_hasStrictFDerivAt

#check TopComb.CompactNonprincipalTube.mem_blowUp_iff_of_equiv
/--
info: 'TopComb.CompactNonprincipalTube.mem_blowUp_iff_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.mem_blowUp_iff_of_equiv

#check TopComb.CompactNonprincipalTube.ConicAt.of_equiv
/--
info: 'TopComb.CompactNonprincipalTube.ConicAt.of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.ConicAt.of_equiv

#check TopComb.CompactNonprincipalTube.conicAt_iff_of_hasStrictFDerivAt_equiv
/--
info: 'TopComb.CompactNonprincipalTube.conicAt_iff_of_hasStrictFDerivAt_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.conicAt_iff_of_hasStrictFDerivAt_equiv

#check TopComb.CompactNonprincipalTube.mem_blowUp_prod_univ
/--
info: 'TopComb.CompactNonprincipalTube.mem_blowUp_prod_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.mem_blowUp_prod_univ

#check TopComb.CompactNonprincipalTube.conicAt_prod_univ
/--
info: 'TopComb.CompactNonprincipalTube.conicAt_prod_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.conicAt_prod_univ

#check TopComb.CompactNonprincipalTube.conicAt_iff_of_surjective
/--
info: 'TopComb.CompactNonprincipalTube.conicAt_iff_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.conicAt_iff_of_surjective

#check TopComb.CompactNonprincipalTube.ConicAt.of_cone
/--
info: 'TopComb.CompactNonprincipalTube.ConicAt.of_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.ConicAt.of_cone

-- TopComb.TransformationGroups.CompactNonprincipalTube.IncreaseDirection

#check TopComb.NonprincipalTube.InvariantRetraction.hasStrictFDerivAt
/--
info: 'TopComb.NonprincipalTube.InvariantRetraction.hasStrictFDerivAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.hasStrictFDerivAt

#check TopComb.CompactNonprincipalTube.exists_inner_ge
/--
info: 'TopComb.CompactNonprincipalTube.exists_inner_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_inner_ge

#check TopComb.CompactNonprincipalTube.exists_infDist_add_le
/--
info: 'TopComb.CompactNonprincipalTube.exists_infDist_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_infDist_add_le

-- TopComb.TransformationGroups.CompactNonprincipalTube.DistanceIntegral

#check TopComb.CompactNonprincipalTube.zpow_le_of_le_two_mul
/--
info: 'TopComb.CompactNonprincipalTube.zpow_le_of_le_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.zpow_le_of_le_two_mul

#check TopComb.CompactNonprincipalTube.distKernel
/--
info: 'TopComb.CompactNonprincipalTube.distKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.distKernel

#check TopComb.CompactNonprincipalTube.distIntegral
/--
info: 'TopComb.CompactNonprincipalTube.distIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.distIntegral

#check TopComb.CompactNonprincipalTube.infDist_pos_of_notMem
/--
info: 'TopComb.CompactNonprincipalTube.infDist_pos_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.infDist_pos_of_notMem

#check TopComb.CompactNonprincipalTube.of_distKernel_ne_zero
/--
info: 'TopComb.CompactNonprincipalTube.of_distKernel_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.of_distKernel_ne_zero

#check TopComb.CompactNonprincipalTube.norm_distKernel_le
/--
info: 'TopComb.CompactNonprincipalTube.norm_distKernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.norm_distKernel_le

#check TopComb.CompactNonprincipalTube.continuousOn_distKernel
/--
info: 'TopComb.CompactNonprincipalTube.continuousOn_distKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.continuousOn_distKernel

#check TopComb.CompactNonprincipalTube.hasFDerivAt_distKernel
/--
info: 'TopComb.CompactNonprincipalTube.hasFDerivAt_distKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.hasFDerivAt_distKernel

#check TopComb.CompactNonprincipalTube.fderiv_eq_zero_of_support
/--
info: 'TopComb.CompactNonprincipalTube.fderiv_eq_zero_of_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.fderiv_eq_zero_of_support

#check TopComb.CompactNonprincipalTube.exists_norm_le_of_support
/--
info: 'TopComb.CompactNonprincipalTube.exists_norm_le_of_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_norm_le_of_support

#check TopComb.CompactNonprincipalTube.integrable_indicator_closedBall
/--
info: 'TopComb.CompactNonprincipalTube.integrable_indicator_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.integrable_indicator_closedBall

#check TopComb.CompactNonprincipalTube.aestronglyMeasurable_distKernel
/--
info: 'TopComb.CompactNonprincipalTube.aestronglyMeasurable_distKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.aestronglyMeasurable_distKernel

#check TopComb.CompactNonprincipalTube.ae_infDist_pos
/--
info: 'TopComb.CompactNonprincipalTube.ae_infDist_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.ae_infDist_pos

#check TopComb.CompactNonprincipalTube.integrable_distKernel
/--
info: 'TopComb.CompactNonprincipalTube.integrable_distKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.integrable_distKernel

#check TopComb.CompactNonprincipalTube.hasFDerivAt_distIntegral
/--
info: 'TopComb.CompactNonprincipalTube.hasFDerivAt_distIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.hasFDerivAt_distIntegral

#check TopComb.CompactNonprincipalTube.contDiffOn_distIntegral
/--
info: 'TopComb.CompactNonprincipalTube.contDiffOn_distIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.contDiffOn_distIntegral

#check TopComb.CompactNonprincipalTube.exists_norm_distIntegral_le
/--
info: 'TopComb.CompactNonprincipalTube.exists_norm_distIntegral_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_norm_distIntegral_le

#check TopComb.CompactNonprincipalTube.weightedBound_distIntegral
/--
info: 'TopComb.CompactNonprincipalTube.weightedBound_distIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.weightedBound_distIntegral

-- TopComb.TransformationGroups.CompactNonprincipalTube.RegularizedDistance

#check TopComb.CompactNonprincipalTube.radialBump
/--
info: 'TopComb.CompactNonprincipalTube.radialBump' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.radialBump

#check TopComb.CompactNonprincipalTube.contDiff_radialBump
/--
info: 'TopComb.CompactNonprincipalTube.contDiff_radialBump' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.contDiff_radialBump

#check TopComb.CompactNonprincipalTube.radialBump_nonneg
/--
info: 'TopComb.CompactNonprincipalTube.radialBump_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.radialBump_nonneg

#check TopComb.CompactNonprincipalTube.radialBump_eq_zero
/--
info: 'TopComb.CompactNonprincipalTube.radialBump_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.radialBump_eq_zero

#check TopComb.CompactNonprincipalTube.radialBump_eq_one
/--
info: 'TopComb.CompactNonprincipalTube.radialBump_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.radialBump_eq_one

#check TopComb.CompactNonprincipalTube.radialBump_le_of_norm_le
/--
info: 'TopComb.CompactNonprincipalTube.radialBump_le_of_norm_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.radialBump_le_of_norm_le

#check TopComb.CompactNonprincipalTube.radialBump_support
/--
info: 'TopComb.CompactNonprincipalTube.radialBump_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.radialBump_support

#check TopComb.CompactNonprincipalTube.distKernel_radialBump_nonneg
/--
info: 'TopComb.CompactNonprincipalTube.distKernel_radialBump_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.distKernel_radialBump_nonneg

#check TopComb.CompactNonprincipalTube.distKernel_one
/--
info: 'TopComb.CompactNonprincipalTube.distKernel_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.distKernel_one

#check TopComb.CompactNonprincipalTube.lt_of_distKernel_ne_zero
/--
info: 'TopComb.CompactNonprincipalTube.lt_of_distKernel_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.lt_of_distKernel_ne_zero

#check TopComb.CompactNonprincipalTube.regDist
/--
info: 'TopComb.CompactNonprincipalTube.regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.regDist

#check TopComb.CompactNonprincipalTube.regDist_eq
/--
info: 'TopComb.CompactNonprincipalTube.regDist_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.regDist_eq

#check TopComb.CompactNonprincipalTube.regDist_nonneg
/--
info: 'TopComb.CompactNonprincipalTube.regDist_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.regDist_nonneg

#check TopComb.CompactNonprincipalTube.regDist_eq_zero
/--
info: 'TopComb.CompactNonprincipalTube.regDist_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.regDist_eq_zero

#check TopComb.CompactNonprincipalTube.contDiffOn_regDist
/--
info: 'TopComb.CompactNonprincipalTube.contDiffOn_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.contDiffOn_regDist

#check TopComb.CompactNonprincipalTube.weightedBound_regDist
/--
info: 'TopComb.CompactNonprincipalTube.weightedBound_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.weightedBound_regDist

#check TopComb.CompactNonprincipalTube.exists_regDist_le
/--
info: 'TopComb.CompactNonprincipalTube.exists_regDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_regDist_le

#check TopComb.CompactNonprincipalTube.exists_le_regDist
/--
info: 'TopComb.CompactNonprincipalTube.exists_le_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_le_regDist

#check TopComb.CompactNonprincipalTube.regDist_pos_iff
/--
info: 'TopComb.CompactNonprincipalTube.regDist_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.regDist_pos_iff

#check TopComb.CompactNonprincipalTube.continuous_regDist
/--
info: 'TopComb.CompactNonprincipalTube.continuous_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.continuous_regDist

#check TopComb.CompactNonprincipalTube.regDist_map
/--
info: 'TopComb.CompactNonprincipalTube.regDist_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.regDist_map

#check TopComb.CompactNonprincipalTube.le_fderiv_regDist
/--
info: 'TopComb.CompactNonprincipalTube.le_fderiv_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.le_fderiv_regDist

-- TopComb.TransformationGroups.CompactNonprincipalTube.FlatFunctions

#check TopComb.CompactNonprincipalTube.nearSet
/--
info: 'TopComb.CompactNonprincipalTube.nearSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.nearSet

#check TopComb.CompactNonprincipalTube.hasFDerivAt_zero_of_flat
/--
info: 'TopComb.CompactNonprincipalTube.hasFDerivAt_zero_of_flat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.hasFDerivAt_zero_of_flat

#check TopComb.CompactNonprincipalTube.contDiff_of_flat
/--
info: 'TopComb.CompactNonprincipalTube.contDiff_of_flat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.contDiff_of_flat

#check TopComb.CompactNonprincipalTube.expNegInvGlue_le
/--
info: 'TopComb.CompactNonprincipalTube.expNegInvGlue_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.expNegInvGlue_le

#check TopComb.CompactNonprincipalTube.hasDerivAt_expNegInvGlue
/--
info: 'TopComb.CompactNonprincipalTube.hasDerivAt_expNegInvGlue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.hasDerivAt_expNegInvGlue

#check TopComb.CompactNonprincipalTube.weightedBound_expNegInvGlue_regDist
/--
info: 'TopComb.CompactNonprincipalTube.weightedBound_expNegInvGlue_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.weightedBound_expNegInvGlue_regDist

#check TopComb.CompactNonprincipalTube.contDiff_expNegInvGlue_regDist
/--
info: 'TopComb.CompactNonprincipalTube.contDiff_expNegInvGlue_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.contDiff_expNegInvGlue_regDist

-- TopComb.TransformationGroups.CompactNonprincipalTube.RadialField

#check TopComb.CompactNonprincipalTube.logForm
/--
info: 'TopComb.CompactNonprincipalTube.logForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.logForm

#check TopComb.CompactNonprincipalTube.levelPart
/--
info: 'TopComb.CompactNonprincipalTube.levelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.levelPart

#check TopComb.CompactNonprincipalTube.IsRadialFunction
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction

#check TopComb.CompactNonprincipalTube.regularSet
/--
info: 'TopComb.CompactNonprincipalTube.regularSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.regularSet

#check TopComb.CompactNonprincipalTube.logGrad
/--
info: 'TopComb.CompactNonprincipalTube.logGrad' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.logGrad

#check TopComb.CompactNonprincipalTube.radialField
/--
info: 'TopComb.CompactNonprincipalTube.radialField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.radialField

#check TopComb.CompactNonprincipalTube.iterField
/--
info: 'TopComb.CompactNonprincipalTube.iterField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.iterField

#check TopComb.CompactNonprincipalTube.inner_logGrad
/--
info: 'TopComb.CompactNonprincipalTube.inner_logGrad' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.inner_logGrad

#check TopComb.CompactNonprincipalTube.norm_logGrad
/--
info: 'TopComb.CompactNonprincipalTube.norm_logGrad' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.norm_logGrad

#check TopComb.CompactNonprincipalTube.iterField_one
/--
info: 'TopComb.CompactNonprincipalTube.iterField_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.iterField_one

#check TopComb.CompactNonprincipalTube.logForm_fderiv
/--
info: 'TopComb.CompactNonprincipalTube.logForm_fderiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.logForm_fderiv

#check TopComb.CompactNonprincipalTube.logForm_radialField
/--
info: 'TopComb.CompactNonprincipalTube.logForm_radialField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.logForm_radialField

#check TopComb.CompactNonprincipalTube.fderiv_radialField
/--
info: 'TopComb.CompactNonprincipalTube.fderiv_radialField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.fderiv_radialField

#check TopComb.CompactNonprincipalTube.fderiv_apply_radialField
/--
info: 'TopComb.CompactNonprincipalTube.fderiv_apply_radialField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.fderiv_apply_radialField

#check TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_pos
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_pos

#check TopComb.CompactNonprincipalTube.IsRadialFunction.hasFDerivAt
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.hasFDerivAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.hasFDerivAt

#check TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logDeriv
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logDeriv

#check TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_pos_inter
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_pos_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_pos_inter

#check TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logForm
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logForm

#check TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logGrad
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logGrad' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_logGrad

#check TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_regularSet
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_regularSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.isOpen_regularSet

#check TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_radialField
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_radialField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_radialField

#check TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_iterField
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_iterField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.contDiffOn_iterField

#check TopComb.CompactNonprincipalTube.IsRadialFunction.mem_regularSet
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.mem_regularSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.mem_regularSet

#check TopComb.CompactNonprincipalTube.IsRadialFunction.logForm_map
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.logForm_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.logForm_map

#check TopComb.CompactNonprincipalTube.IsRadialFunction.radialField_map
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.radialField_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.radialField_map

#check TopComb.CompactNonprincipalTube.IsRadialFunction.weightedBound_logForm
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.weightedBound_logForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.weightedBound_logForm

#check TopComb.CompactNonprincipalTube.IsRadialFunction.weightedBound_iterField
/--
info: 'TopComb.CompactNonprincipalTube.IsRadialFunction.weightedBound_iterField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsRadialFunction.weightedBound_iterField

-- TopComb.TransformationGroups.CompactNonprincipalTube.RadialFlow

#check TopComb.CompactNonprincipalTube.CutoffField
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField

#check TopComb.CompactNonprincipalTube.exists_cutoffField
/--
info: 'TopComb.CompactNonprincipalTube.exists_cutoffField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_cutoffField

#check TopComb.CompactNonprincipalTube.CutoffField.flow
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.flow

#check TopComb.CompactNonprincipalTube.CutoffField.flow_zero
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.flow_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.flow_zero

#check TopComb.CompactNonprincipalTube.CutoffField.hasDerivAt_flow
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.hasDerivAt_flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.hasDerivAt_flow

#check TopComb.CompactNonprincipalTube.CutoffField.contDiff_flow
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.contDiff_flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.contDiff_flow

#check TopComb.CompactNonprincipalTube.CutoffField.fderiv_toFun
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.fderiv_toFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.fderiv_toFun

#check TopComb.CompactNonprincipalTube.CutoffField.flow_mem
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.flow_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.flow_mem

#check TopComb.CompactNonprincipalTube.CutoffField.flow_eq_of_toFun_eq_zero
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.flow_eq_of_toFun_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.flow_eq_of_toFun_eq_zero

#check TopComb.CompactNonprincipalTube.CutoffField.hasDerivAt_comp_flow
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.hasDerivAt_comp_flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.hasDerivAt_comp_flow

#check TopComb.CompactNonprincipalTube.CutoffField.monotone_comp_flow
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.monotone_comp_flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.monotone_comp_flow

#check TopComb.CompactNonprincipalTube.CutoffField.antitone_comp_flow_mul_exp
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.antitone_comp_flow_mul_exp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.antitone_comp_flow_mul_exp

#check TopComb.CompactNonprincipalTube.CutoffField.flow_spec
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.flow_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.flow_spec

#check TopComb.CompactNonprincipalTube.CutoffField.eq_flow
/--
info: 'TopComb.CompactNonprincipalTube.CutoffField.eq_flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.CutoffField.eq_flow

#check TopComb.CompactNonprincipalTube.IsFlowLines
/--
info: 'TopComb.CompactNonprincipalTube.IsFlowLines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsFlowLines

#check TopComb.CompactNonprincipalTube.exists_isFlowLines
/--
info: 'TopComb.CompactNonprincipalTube.exists_isFlowLines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_isFlowLines

-- TopComb.TransformationGroups.CompactNonprincipalTube.RadialEndPoint

#check TopComb.CompactNonprincipalTube.IsEndPoint
/--
info: 'TopComb.CompactNonprincipalTube.IsEndPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsEndPoint

#check TopComb.CompactNonprincipalTube.exists_isEndPoint
/--
info: 'TopComb.CompactNonprincipalTube.exists_isEndPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_isEndPoint

#check TopComb.CompactNonprincipalTube.IsFlowLines.continuousWithinAt
/--
info: 'TopComb.CompactNonprincipalTube.IsFlowLines.continuousWithinAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsFlowLines.continuousWithinAt

#check TopComb.CompactNonprincipalTube.IsEndPoint.tendsto
/--
info: 'TopComb.CompactNonprincipalTube.IsEndPoint.tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsEndPoint.tendsto

#check TopComb.CompactNonprincipalTube.IsEndPoint.mem
/--
info: 'TopComb.CompactNonprincipalTube.IsEndPoint.mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsEndPoint.mem

#check TopComb.CompactNonprincipalTube.IsEndPoint.flow
/--
info: 'TopComb.CompactNonprincipalTube.IsEndPoint.flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsEndPoint.flow

#check TopComb.CompactNonprincipalTube.IsEndPoint.smul
/--
info: 'TopComb.CompactNonprincipalTube.IsEndPoint.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsEndPoint.smul

#check TopComb.CompactNonprincipalTube.IsEndPoint.continuousOn
/--
info: 'TopComb.CompactNonprincipalTube.IsEndPoint.continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsEndPoint.continuousOn

#check TopComb.CompactNonprincipalTube.IsEndPoint.continuousOn_flatCurve
/--
info: 'TopComb.CompactNonprincipalTube.IsEndPoint.continuousOn_flatCurve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.IsEndPoint.continuousOn_flatCurve

-- TopComb.TransformationGroups.CompactNonprincipalTube.ConicRadialFunction

#check TopComb.CompactNonprincipalTube.weightedBound_logDeriv_regDist
/--
info: 'TopComb.CompactNonprincipalTube.weightedBound_logDeriv_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.weightedBound_logDeriv_regDist

#check TopComb.CompactNonprincipalTube.exists_isRadialFunction_regDist
/--
info: 'TopComb.CompactNonprincipalTube.exists_isRadialFunction_regDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_isRadialFunction_regDist

-- TopComb.TransformationGroups.CompactNonprincipalTube.RadialTube

#check TopComb.CompactNonprincipalTube.mem_fixedLocus_bot
/--
info: 'TopComb.CompactNonprincipalTube.mem_fixedLocus_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.mem_fixedLocus_bot

#check TopComb.CompactNonprincipalTube.apply_retract'
/--
info: 'TopComb.CompactNonprincipalTube.apply_retract'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.apply_retract'

#check TopComb.CompactNonprincipalTube.retract_apply
/--
info: 'TopComb.CompactNonprincipalTube.retract_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.retract_apply

#check TopComb.CompactNonprincipalTube.contMDiffWithinAt_flow
/--
info: 'TopComb.CompactNonprincipalTube.contMDiffWithinAt_flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.contMDiffWithinAt_flow

#check TopComb.CompactNonprincipalTube.isFoliatedTube_of_isRadialFunction
/--
info: 'TopComb.CompactNonprincipalTube.isFoliatedTube_of_isRadialFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.isFoliatedTube_of_isRadialFunction

#check TopComb.CompactNonprincipalTube.exists_curve_of_isRadialFunction
/--
info: 'TopComb.CompactNonprincipalTube.exists_curve_of_isRadialFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_curve_of_isRadialFunction

-- TopComb.TransformationGroups.CompactNonprincipalTube.OrbitTypeCones

#check TopComb.CompactNonprincipalTube.conicAt_iff_chart
/--
info: 'TopComb.CompactNonprincipalTube.conicAt_iff_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.conicAt_iff_chart

#check TopComb.CompactNonprincipalTube.conicAt_chart_of_stabilizer
/--
info: 'TopComb.CompactNonprincipalTube.conicAt_chart_of_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.conicAt_chart_of_stabilizer

-- TopComb.TransformationGroups.CompactNonprincipalTube.Tube

#check TopComb.CompactNonprincipalTube.orthogonalEquiv
/--
info: 'TopComb.CompactNonprincipalTube.orthogonalEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.orthogonalEquiv

#check TopComb.CompactNonprincipalTube.exists_isFoliatedTube_of_conic
/--
info: 'TopComb.CompactNonprincipalTube.exists_isFoliatedTube_of_conic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_isFoliatedTube_of_conic

#check TopComb.CompactNonprincipalTube.exists_isFoliatedTube_of_stabilizer
/--
info: 'TopComb.CompactNonprincipalTube.exists_isFoliatedTube_of_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactNonprincipalTube.exists_isFoliatedTube_of_stabilizer
