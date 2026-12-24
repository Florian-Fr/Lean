module

import TopComb.KTheory.FixedPointRepresentationExamples.SemifreeCircleAction
import TopComb.KTheory.FixedPointRepresentationExamples.ConnectedSumConnectivity
import TopComb.KTheory.FixedPointRepresentationExamples.StableFramings
import TopComb.KTheory.FixedPointRepresentationExamples.ConnectedSumFramings
import TopComb.KTheory.FixedPointRepresentationExamples.OrderFive
import TopComb.KTheory.FixedPointRepresentationExamples.OrderFiveConnectedSums
import TopComb.KTheory.FixedPointRepresentationExamples.UnitaryOddHomotopy
import TopComb.KTheory.FixedPointRepresentationExamples.OddOrderCohomology
import TopComb.KTheory.FixedPointRepresentationExamples.LieGroupFramings
import TopComb.KTheory.FixedPointRepresentationExamples.SpecialUnitaryManifold
import TopComb.KTheory.FixedPointRepresentationExamples.SpecialUnitaryActions

/-! The theorems on examples for the representations at the fixed points in
`TopComb/KTheory/FixedPointRepresentationExamples/`: each `#print axioms` is guarded to list only
Lean's three standard axioms. -/

#check TopComb.projectionTwist_normSq
/-- info: 'TopComb.projectionTwist_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectionTwist_normSq

#check TopComb.projectionTwist_comp_fst
/-- info: 'TopComb.projectionTwist_comp_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectionTwist_comp_fst

#check TopComb.projectionTwist_comp_snd
/-- info: 'TopComb.projectionTwist_comp_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectionTwist_comp_snd

#check TopComb.equatorCoord_rotation
/-- info: 'TopComb.equatorCoord_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equatorCoord_rotation

#check TopComb.equatorRotation_zero
/-- info: 'TopComb.equatorRotation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equatorRotation_zero

#check TopComb.tripleCoord_tripleTwist
/-- info: 'TopComb.tripleCoord_tripleTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tripleCoord_tripleTwist

#check TopComb.ext_equatorCoord
/-- info: 'TopComb.ext_equatorCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ext_equatorCoord

#check TopComb.ext_tripleCoord
/-- info: 'TopComb.ext_tripleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ext_tripleCoord

#check TopComb.norm_sq_eq_equatorCoord
/-- info: 'TopComb.norm_sq_eq_equatorCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_eq_equatorCoord

#check TopComb.norm_sq_eq_tripleCoord
/-- info: 'TopComb.norm_sq_eq_tripleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_eq_tripleCoord

#check TopComb.equator_equation
/-- info: 'TopComb.equator_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equator_equation

#check TopComb.circle_mul_conj
/-- info: 'TopComb.circle_mul_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_mul_conj

#check TopComb.norm_equatorRotation
/-- info: 'TopComb.norm_equatorRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_equatorRotation

#check TopComb.norm_tripleTwist
/-- info: 'TopComb.norm_tripleTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_tripleTwist

#check TopComb.equatorRotation_mul
/-- info: 'TopComb.equatorRotation_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equatorRotation_mul

#check TopComb.tripleTwist_mul
/-- info: 'TopComb.tripleTwist_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tripleTwist_mul

#check TopComb.equatorRotation_one
/-- info: 'TopComb.equatorRotation_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equatorRotation_one

#check TopComb.tripleTwist_one
/-- info: 'TopComb.tripleTwist_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tripleTwist_one

#check TopComb.contDiff_equatorCoord
/-- info: 'TopComb.contDiff_equatorCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_equatorCoord

#check TopComb.contDiff_tripleCoord
/-- info: 'TopComb.contDiff_tripleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_tripleCoord

#check TopComb.contDiff_twistCoord
/-- info: 'TopComb.contDiff_twistCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_twistCoord

#check TopComb.contDiff_tripleTwist
/-- info: 'TopComb.contDiff_tripleTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_tripleTwist

#check TopComb.contDiff_equatorRotation
/-- info: 'TopComb.contDiff_equatorRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_equatorRotation

#check TopComb.contMDiffSMul_semifreeCircleAction
/-- info: 'TopComb.contMDiffSMul_semifreeCircleAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_semifreeCircleAction

#check TopComb.equatorCoord_equatorAxisPoint
/-- info: 'TopComb.equatorCoord_equatorAxisPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equatorCoord_equatorAxisPoint

#check TopComb.smul_fixedSphereMap
/-- info: 'TopComb.smul_fixedSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_fixedSphereMap

#check TopComb.smul_fixedCircleMap
/-- info: 'TopComb.smul_fixedCircleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_fixedCircleMap

#check TopComb.mem_range_of_smul_eq
/-- info: 'TopComb.mem_range_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_of_smul_eq

#check TopComb.semifree_semifreeCircleAction
/-- info: 'TopComb.semifree_semifreeCircleAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.semifree_semifreeCircleAction

#check TopComb.fixedPoints_semifreeCircleAction
/-- info: 'TopComb.fixedPoints_semifreeCircleAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_semifreeCircleAction

#check TopComb.continuous_fixedCircleMap
/-- info: 'TopComb.continuous_fixedCircleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fixedCircleMap

#check TopComb.nonempty_fixedPoints_semifreeCircleAction_homeomorph
/-- info: 'TopComb.nonempty_fixedPoints_semifreeCircleAction_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_semifreeCircleAction_homeomorph

#check TopComb.exists_finrank_fixedTangentSubspace_semifreeCircleAction
/-- info: 'TopComb.exists_finrank_fixedTangentSubspace_semifreeCircleAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finrank_fixedTangentSubspace_semifreeCircleAction

#check TopComb.isNConnected_map_of_spaces
/-- info: 'TopComb.isNConnected_map_of_spaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_map_of_spaces

#check TopComb.isNConnected_target
/-- info: 'TopComb.isNConnected_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_target

#check TopComb.isNConnected_source
/-- info: 'TopComb.isNConnected_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_source

#check TopComb.isNConnected_ne_zero
/-- info: 'TopComb.isNConnected_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_ne_zero

#check TopComb.isNConnected_subtypeVal_of_isNConnected
/-- info: 'TopComb.isNConnected_subtypeVal_of_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_subtypeVal_of_isNConnected

#check TopComb.isNConnected_puncture
/-- info: 'TopComb.isNConnected_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_puncture

#check TopComb.isNConnected_connectedSum
/-- info: 'TopComb.isNConnected_connectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_connectedSum

#check TopComb.HasFraming.isStablyTrivial
/-- info: 'TopComb.HasFraming.isStablyTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFraming.isStablyTrivial

#check TopComb.exists_hasFraming
/-- info: 'TopComb.exists_hasFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hasFraming

#check TopComb.HasFraming.congr
/-- info: 'TopComb.HasFraming.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFraming.congr

#check TopComb.HasFraming.prod
/-- info: 'TopComb.HasFraming.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFraming.prod

#check TopComb.HasFraming.of_isLocalDiffeomorph
/-- info: 'TopComb.HasFraming.of_isLocalDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFraming.of_isLocalDiffeomorph

#check TopComb.continuous_ballCutoff
/-- info: 'TopComb.continuous_ballCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ballCutoff

#check TopComb.ballCutoff_of_norm_le
/-- info: 'TopComb.ballCutoff_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballCutoff_of_norm_le

#check TopComb.ballCutoff_of_two_le
/-- info: 'TopComb.ballCutoff_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballCutoff_of_two_le

#check TopComb.continuous_extend_ballCutoff
/-- info: 'TopComb.continuous_extend_ballCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_extend_ballCutoff

#check TopComb.norm_sq_add_ballHeight_pos
/-- info: 'TopComb.norm_sq_add_ballHeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_add_ballHeight_pos

#check TopComb.involutive_ballReflectionMap
/-- info: 'TopComb.involutive_ballReflectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutive_ballReflectionMap

#check TopComb.isContinuousFamily_ballReflection
/-- info: 'TopComb.isContinuousFamily_ballReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_ballReflection

#check TopComb.ballReflection_of_norm_eq_one
/-- info: 'TopComb.ballReflection_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballReflection_of_norm_eq_one

#check TopComb.HasFraming.exists_eq_on_ball
/-- info: 'TopComb.HasFraming.exists_eq_on_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasFraming.exists_eq_on_ball

#check TopComb.hasFraming_of_isClosed
/-- info: 'TopComb.hasFraming_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasFraming_of_isClosed

#check TopComb.continuousOn_framing_comp
/-- info: 'TopComb.continuousOn_framing_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_framing_comp

#check TopComb.bijective_framing_comp
/-- info: 'TopComb.bijective_framing_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_framing_comp

#check TopComb.hasFraming_connectedSum
/-- info: 'TopComb.hasFraming_connectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasFraming_connectedSum

#check TopComb.isStablyTrivial_tangentBundleOf_connectedSum
/-- info: 'TopComb.isStablyTrivial_tangentBundleOf_connectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_tangentBundleOf_connectedSum

#check TopComb.X_pow_five_sub_one_dvd_fiveProjector
/-- info: 'TopComb.X_pow_five_sub_one_dvd_fiveProjector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.X_pow_five_sub_one_dvd_fiveProjector

#check TopComb.exists_trace_eq_of_pow_five
/-- info: 'TopComb.exists_trace_eq_of_pow_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_trace_eq_of_pow_five

#check TopComb.isIntegral_charEval
/-- info: 'TopComb.isIntegral_charEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntegral_charEval

#check TopComb.eq_zero_of_one_sub_pow_dvd
/-- info: 'TopComb.eq_zero_of_one_sub_pow_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_one_sub_pow_dvd

#check TopComb.nonempty_tangentRep_iso_of_card_eq_five
/-- info: 'TopComb.nonempty_tangentRep_iso_of_card_eq_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_card_eq_five

#check TopComb.nonempty_tangentRep_iso_of_isStablyDivisible_five
/-- info: 'TopComb.nonempty_tangentRep_iso_of_isStablyDivisible_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_isStablyDivisible_five

#check TopComb.finrank_fixedTangentSubspace_eq_zero
/-- info: 'TopComb.finrank_fixedTangentSubspace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedTangentSubspace_eq_zero

#check TopComb.nonempty_tangentRep_iso_of_isNConnected_three
/-- info: 'TopComb.nonempty_tangentRep_iso_of_isNConnected_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_isNConnected_three

#check TopComb.IsConnectedSumOfSphereProducts.isNConnected
/-- info: 'TopComb.IsConnectedSumOfSphereProducts.isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConnectedSumOfSphereProducts.isNConnected

#check TopComb.IsConnectedSumOfSphereProducts.isStablyTrivial
/-- info: 'TopComb.IsConnectedSumOfSphereProducts.isStablyTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConnectedSumOfSphereProducts.isStablyTrivial

#check TopComb.IsConnectedSumOfSphereProducts.compactSpace_t2Space
/-- info: 'TopComb.IsConnectedSumOfSphereProducts.compactSpace_t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConnectedSumOfSphereProducts.compactSpace_t2Space

#check TopComb.nonempty_tangentRep_iso_of_isConnectedSumOfSphereProducts
/-- info: 'TopComb.nonempty_tangentRep_iso_of_isConnectedSumOfSphereProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_isConnectedSumOfSphereProducts

#check TopComb.KTheory.exists_sphereDegree
/-- info: 'TopComb.KTheory.exists_sphereDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_sphereDegree

#check TopComb.exists_suspensionDegree
/-- info: 'TopComb.exists_suspensionDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_suspensionDegree

#check TopComb.clutchClass_mul
/-- info: 'TopComb.clutchClass_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchClass_mul

#check TopComb.clutchClass_eq_zero
/-- info: 'TopComb.clutchClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchClass_eq_zero

#check TopComb.nullhomotopic_of_clutchClass
/-- info: 'TopComb.nullhomotopic_of_clutchClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_of_clutchClass

#check TopComb.exists_injective_homotopyGroup_unitaryGroup
/-- info: 'TopComb.exists_injective_homotopyGroup_unitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_homotopyGroup_unitaryGroup

#check TopComb.rho_eq_self_of_injective
/-- info: 'TopComb.rho_eq_self_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rho_eq_self_of_injective

#check TopComb.subsingleton_groupCohomology_of_injective
/-- info: 'TopComb.subsingleton_groupCohomology_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_groupCohomology_of_injective

#check TopComb.subsingleton_groupCohomology_homotopyRep_of_injective
/-- info: 'TopComb.subsingleton_groupCohomology_homotopyRep_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_groupCohomology_homotopyRep_of_injective

#check TopComb.bijective_leftFraming
/-- info: 'TopComb.bijective_leftFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_leftFraming

#check TopComb.continuous_leftFraming
/-- info: 'TopComb.continuous_leftFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_leftFraming

#check TopComb.hasFraming_lieGroup
/-- info: 'TopComb.hasFraming_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasFraming_lieGroup

#check TopComb.finrank_specialUnitaryLie_add_one_le
/-- info: 'TopComb.finrank_specialUnitaryLie_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_specialUnitaryLie_add_one_le

#check TopComb.exists_lieGroup_specialUnitaryGroup
/-- info: 'TopComb.exists_lieGroup_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lieGroup_specialUnitaryGroup

#check TopComb.finrank_add_one_le_of_homeomorph_specialUnitaryGroup
/-- info: 'TopComb.finrank_add_one_le_of_homeomorph_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_add_one_le_of_homeomorph_specialUnitaryGroup

#check TopComb.simplyConnectedSpace_specialUnitaryGroup
/-- info: 'TopComb.simplyConnectedSpace_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_specialUnitaryGroup

#check TopComb.exists_injective_homotopyGroup_hom
/-- info: 'TopComb.exists_injective_homotopyGroup_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_homotopyGroup_hom

#check TopComb.subsingleton_homotopyGroup_specialUnitaryGroup
/-- info: 'TopComb.subsingleton_homotopyGroup_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_specialUnitaryGroup

#check TopComb.exists_injective_homotopyGroup_specialUnitaryGroup
/-- info: 'TopComb.exists_injective_homotopyGroup_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_homotopyGroup_specialUnitaryGroup

#check TopComb.nonempty_tangentRep_iso_of_trivial_tangentBundle
/-- info: 'TopComb.nonempty_tangentRep_iso_of_trivial_tangentBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_trivial_tangentBundle

#check TopComb.sq_le_two_mul_three_pow
/-- info: 'TopComb.sq_le_two_mul_three_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_le_two_mul_three_pow

#check TopComb.nonempty_tangentRep_iso_of_homeomorph_specialUnitaryGroup
/-- info: 'TopComb.nonempty_tangentRep_iso_of_homeomorph_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_of_homeomorph_specialUnitaryGroup

#check TopComb.nonempty_tangentRep_iso_specialUnitaryGroup
/-- info: 'TopComb.nonempty_tangentRep_iso_specialUnitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_tangentRep_iso_specialUnitaryGroup
