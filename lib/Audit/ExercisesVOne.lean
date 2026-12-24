module

import TopComb.TransformationGroups.ExercisesVOneSetup
import TopComb.TransformationGroups.ExercisesVOneSections
import TopComb.TransformationGroups.ExercisesVOneMaps
import TopComb.TransformationGroups.ExercisesVOneClasses
import TopComb.TransformationGroups.ExercisesVOneSingular
import TopComb.TransformationGroups.ExercisesVOneTwisted
import TopComb.TransformationGroups.ExercisesVOneMonodromy
import TopComb.TransformationGroups.ExercisesVOneMonodromyHalves
import TopComb.TransformationGroups.ExercisesVOneMonodromyRegular
import TopComb.TransformationGroups.ExercisesVOneMonodromySections
import TopComb.TransformationGroups.ExercisesVOneMonodromySingular
import TopComb.TransformationGroups.ExercisesVOneMonodromyClasses

/-! # Axiom audit of the library: Exercise V.1

Prints the statements of the library modules for Exercise V.1 of Bredon's *Introduction to
Compact Transformation Groups* (`O(n)`-spaces over `D³ × S¹`) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ExercisesVOne.lean`. -/

/-! ### `TopComb.TransformationGroups.ExercisesVOneSetup` -/

#check TopComb.SolidTorus
/-- info: 'TopComb.SolidTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidTorus

#check TopComb.SolidTorusBoundary
/-- info: 'TopComb.SolidTorusBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidTorusBoundary

#check TopComb.TrivialPrincipal
/-- info: 'TopComb.TrivialPrincipal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal

#check TopComb.TrivialPrincipal.hasEquivariantCharts
/-- info: 'TopComb.TrivialPrincipal.hasEquivariantCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.hasEquivariantCharts

#check TopComb.TrivialPrincipal.homeomorph
/-- info: 'TopComb.TrivialPrincipal.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.homeomorph

#check TopComb.TrivialPrincipal.continuous_proj
/-- info: 'TopComb.TrivialPrincipal.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.continuous_proj

#check TopComb.TrivialPrincipal.homeomorph_mul
/-- info: 'TopComb.TrivialPrincipal.homeomorph_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.homeomorph_mul

#check TopComb.TrivialPrincipal.instContinuousSMulOfContinuousMul
/-- info: 'TopComb.TrivialPrincipal.instContinuousSMulOfContinuousMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.instContinuousSMulOfContinuousMul

#check TopComb.TrivialPrincipal.instMulAction
/-- info: 'TopComb.TrivialPrincipal.instMulAction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.instMulAction

#check TopComb.TrivialPrincipal.instT2Space
/-- info: 'TopComb.TrivialPrincipal.instT2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.instT2Space

#check TopComb.TrivialPrincipal.instTopologicalSpace
/-- info: 'TopComb.TrivialPrincipal.instTopologicalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.instTopologicalSpace

#check TopComb.TrivialPrincipal.proj
/-- info: 'TopComb.TrivialPrincipal.proj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.proj

#check TopComb.TrivialPrincipal.proj_homeomorph
/-- info: 'TopComb.TrivialPrincipal.proj_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.proj_homeomorph

#check TopComb.circleRotation
/-- info: 'TopComb.circleRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotation

#check TopComb.circleRotation_mem_normalizer
/-- info: 'TopComb.circleRotation_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotation_mem_normalizer

#check TopComb.circleRotation_smul
/-- info: 'TopComb.circleRotation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotation_smul

#check TopComb.circleRotation_smul_sigmaE0
/-- info: 'TopComb.circleRotation_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotation_smul_sigmaE0

#check TopComb.coe_frameCoord
/-- info: 'TopComb.coe_frameCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_frameCoord

#check TopComb.continuous_circleRotation
/-- info: 'TopComb.continuous_circleRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleRotation

#check TopComb.continuous_frameCoord
/-- info: 'TopComb.continuous_frameCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_frameCoord

#check TopComb.continuous_orthogonalGroup_of_smul
/-- info: 'TopComb.continuous_orthogonalGroup_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalGroup_of_smul

#check TopComb.cos_arg_circle
/-- info: 'TopComb.cos_arg_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cos_arg_circle

#check TopComb.exists_solidCollarMap_eq
/-- info: 'TopComb.exists_solidCollarMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_solidCollarMap_eq

#check TopComb.frameCoord
/-- info: 'TopComb.frameCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameCoord

#check TopComb.frameCoord_circleRotation
/-- info: 'TopComb.frameCoord_circleRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameCoord_circleRotation

#check TopComb.frameCoord_mul_of_mem
/-- info: 'TopComb.frameCoord_mul_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameCoord_mul_of_mem

#check TopComb.frameCoord_mul_of_neg
/-- info: 'TopComb.frameCoord_mul_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameCoord_mul_of_neg

#check TopComb.hereditarilyParacompact_solidTorus
/-- info: 'TopComb.hereditarilyParacompact_solidTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hereditarilyParacompact_solidTorus

#check TopComb.image_solidCollarMap_lt
/-- info: 'TopComb.image_solidCollarMap_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_solidCollarMap_lt

#check TopComb.injective_solidCollarMap
/-- info: 'TopComb.injective_solidCollarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_solidCollarMap

#check TopComb.instConnectedSpaceSolidTorusBoundary
/-- info: 'TopComb.instConnectedSpaceSolidTorusBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instConnectedSpaceSolidTorusBoundary

#check TopComb.mem_one_smul_sigmaE0
/-- info: 'TopComb.mem_one_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_one_smul_sigmaE0

#check TopComb.mem_solidTorusCollar_regular_iff
/-- info: 'TopComb.mem_solidTorusCollar_regular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_solidTorusCollar_regular_iff

#check TopComb.mem_two_smul_sigmaE0
/-- info: 'TopComb.mem_two_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_two_smul_sigmaE0

#check TopComb.normSq_normalizer_smul_sigmaE0
/-- info: 'TopComb.normSq_normalizer_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normSq_normalizer_smul_sigmaE0

#check TopComb.norm_solidCollar
/-- info: 'TopComb.norm_solidCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_solidCollar

#check TopComb.norm_solidCollarMap
/-- info: 'TopComb.norm_solidCollarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_solidCollarMap

#check TopComb.norm_solidTorusCollar_onI
/-- info: 'TopComb.norm_solidTorusCollar_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_solidTorusCollar_onI

#check TopComb.normalizer_smul_sigmaE0
/-- info: 'TopComb.normalizer_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizer_smul_sigmaE0

#check TopComb.sin_arg_circle
/-- info: 'TopComb.sin_arg_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sin_arg_circle

#check TopComb.smul_sigmaE0_fixed
/-- info: 'TopComb.smul_sigmaE0_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_sigmaE0_fixed

#check TopComb.solidCollarMap
/-- info: 'TopComb.solidCollarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidCollarMap

#check TopComb.solidCollarMap_apply
/-- info: 'TopComb.solidCollarMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidCollarMap_apply

#check TopComb.solidCollar_norm_le
/-- info: 'TopComb.solidCollar_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidCollar_norm_le

#check TopComb.solidTorusCollar
/-- info: 'TopComb.solidTorusCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusCollar

#check TopComb.solidTorusCollar_onI
/-- info: 'TopComb.solidTorusCollar_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusCollar_onI

#check TopComb.solidTorusOrbitType
/-- info: 'TopComb.solidTorusOrbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusOrbitType

#check TopComb.solidTorusOrbitType_boundary
/-- info: 'TopComb.solidTorusOrbitType_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusOrbitType_boundary

#check TopComb.solidTorusOrbitType_interior
/-- info: 'TopComb.solidTorusOrbitType_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusOrbitType_interior

/-! ### `TopComb.TransformationGroups.ExercisesVOneSections` -/

#check TopComb.boundaryCircle
/-- info: 'TopComb.boundaryCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryCircle

#check TopComb.circleDegree_rotationMap
/-- info: 'TopComb.circleDegree_rotationMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_rotationMap

#check TopComb.continuous_planeLineCoord
/-- info: 'TopComb.continuous_planeLineCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_planeLineCoord

#check TopComb.continuous_normalizerLineCoord
/-- info: 'TopComb.continuous_normalizerLineCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_normalizerLineCoord

#check TopComb.frameCoord_mul_mem_subgroupOf
/-- info: 'TopComb.frameCoord_mul_mem_subgroupOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameCoord_mul_mem_subgroupOf

#check TopComb.infinite_mapClasses_solidTorusBoundary
/-- info: 'TopComb.infinite_mapClasses_solidTorusBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infinite_mapClasses_solidTorusBoundary

#check TopComb.infinite_sectionClasses_solidTorus
/-- info: 'TopComb.infinite_sectionClasses_solidTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infinite_sectionClasses_solidTorus

#check TopComb.injective_rotationMap_classes
/-- info: 'TopComb.injective_rotationMap_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_rotationMap_classes

#check TopComb.planeLineCoord
/-- info: 'TopComb.planeLineCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord

#check TopComb.planeLineCoord_mk
/-- info: 'TopComb.planeLineCoord_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord_mk

#check TopComb.planeLineCoord_rotationMap
/-- info: 'TopComb.planeLineCoord_rotationMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord_rotationMap

#check TopComb.normalizerLineCoord
/-- info: 'TopComb.normalizerLineCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerLineCoord

#check TopComb.normalizerLineCoord_mk
/-- info: 'TopComb.normalizerLineCoord_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerLineCoord_mk

#check TopComb.normalizerLineCoord_mul_mem
/-- info: 'TopComb.normalizerLineCoord_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerLineCoord_mul_mem

#check TopComb.rotationMap
/-- info: 'TopComb.rotationMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationMap

#check TopComb.smul_sigmaE0_eq_or_of_mem_normalizer
/-- info: 'TopComb.smul_sigmaE0_eq_or_of_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_sigmaE0_eq_or_of_mem_normalizer

#check TopComb.sphereBase
/-- info: 'TopComb.sphereBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereBase

/-! ### `TopComb.TransformationGroups.ExercisesVOneMaps` -/

#check TopComb.boundaryCover
/-- info: 'TopComb.boundaryCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryCover

#check TopComb.boundaryCover_apply
/-- info: 'TopComb.boundaryCover_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryCover_apply

#check TopComb.boundaryLift_add_two_pi
/-- info: 'TopComb.boundaryLift_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryLift_add_two_pi

#check TopComb.boundaryPow
/-- info: 'TopComb.boundaryPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryPow

#check TopComb.boundaryPow_apply
/-- info: 'TopComb.boundaryPow_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryPow_apply

#check TopComb.circleDegree_boundaryPow
/-- info: 'TopComb.circleDegree_boundaryPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_boundaryPow

#check TopComb.circleDegree_comp_boundaryCircle_mul
/-- info: 'TopComb.circleDegree_comp_boundaryCircle_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_comp_boundaryCircle_mul

#check TopComb.circleDegree_mul_two_pi_of_lift
/-- info: 'TopComb.circleDegree_mul_two_pi_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_mul_two_pi_of_lift

#check TopComb.circleRotation_smul_sigmaE1
/-- info: 'TopComb.circleRotation_smul_sigmaE1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotation_smul_sigmaE1

#check TopComb.circleSq
/-- info: 'TopComb.circleSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleSq

#check TopComb.connectedSpace_sphereTwo
/-- info: 'TopComb.connectedSpace_sphereTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_sphereTwo

#check TopComb.continuous_rotationClass
/-- info: 'TopComb.continuous_rotationClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rotationClass

#check TopComb.eq_or_eq_neg_of_sq_eq
/-- info: 'TopComb.eq_or_eq_neg_of_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_or_eq_neg_of_sq_eq

#check TopComb.exists_boundaryLift
/-- info: 'TopComb.exists_boundaryLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_boundaryLift

#check TopComb.exists_rotationClass_eq
/-- info: 'TopComb.exists_rotationClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rotationClass_eq

#check TopComb.exists_rotation_flip_mem
/-- info: 'TopComb.exists_rotation_flip_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rotation_flip_mem

#check TopComb.factorsThrough_rotationCoset
/-- info: 'TopComb.factorsThrough_rotationCoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.factorsThrough_rotationCoset

#check TopComb.flipPow_mem_normalizer_one
/-- info: 'TopComb.flipPow_mem_normalizer_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipPow_mem_normalizer_one

#check TopComb.flipPow_mem_normalizer_two
/-- info: 'TopComb.flipPow_mem_normalizer_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipPow_mem_normalizer_two

#check TopComb.flipPow_smul_sigmaE0
/-- info: 'TopComb.flipPow_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipPow_smul_sigmaE0

#check TopComb.frameCoord_circleRotation_mul
/-- info: 'TopComb.frameCoord_circleRotation_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameCoord_circleRotation_mul

#check TopComb.homotopic_of_circleDegree_eq
/-- info: 'TopComb.homotopic_of_circleDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_circleDegree_eq

#check TopComb.isQuotientMap_boundaryCover
/-- info: 'TopComb.isQuotientMap_boundaryCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_boundaryCover

#check TopComb.isQuotientMap_circleSq
/-- info: 'TopComb.isQuotientMap_circleSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_circleSq

#check TopComb.lineCoordHomeomorph
/-- info: 'TopComb.lineCoordHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineCoordHomeomorph

#check TopComb.lineCoordHomeomorph_apply
/-- info: 'TopComb.lineCoordHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineCoordHomeomorph_apply

#check TopComb.planeLineCoord_lineInv
/-- info: 'TopComb.planeLineCoord_lineInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord_lineInv

#check TopComb.planeLineCoord_mk_mk
/-- info: 'TopComb.planeLineCoord_mk_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord_mk_mk

#check TopComb.planeLineCoord_rotationClass
/-- info: 'TopComb.planeLineCoord_rotationClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord_rotationClass

#check TopComb.planeLineCoord_rotation_smul
/-- info: 'TopComb.planeLineCoord_rotation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord_rotation_smul

#check TopComb.modelLineInv
/-- info: 'TopComb.modelLineInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.modelLineInv

#check TopComb.modelLineInv_lineCoord
/-- info: 'TopComb.modelLineInv_lineCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.modelLineInv_lineCoord

#check TopComb.modelLineInv_sq
/-- info: 'TopComb.modelLineInv_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.modelLineInv_sq

#check TopComb.locallyPathConnectedSpace_sphereTwo
/-- info: 'TopComb.locallyPathConnectedSpace_sphereTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyPathConnectedSpace_sphereTwo

#check TopComb.mem_normalizer_one_of_or
/-- info: 'TopComb.mem_normalizer_one_of_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_one_of_or

#check TopComb.mem_normalizer_one_of_smul
/-- info: 'TopComb.mem_normalizer_one_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_one_of_smul

#check TopComb.mem_normalizer_two_of_smul
/-- info: 'TopComb.mem_normalizer_two_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_two_of_smul

#check TopComb.normalizer_smul_sigmaE1
/-- info: 'TopComb.normalizer_smul_sigmaE1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizer_smul_sigmaE1

#check TopComb.planeFlip_mem_normalizer_one
/-- info: 'TopComb.planeFlip_mem_normalizer_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeFlip_mem_normalizer_one

#check TopComb.planeFlip_mem_normalizer_two
/-- info: 'TopComb.planeFlip_mem_normalizer_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeFlip_mem_normalizer_two

#check TopComb.rotationClass
/-- info: 'TopComb.rotationClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationClass

#check TopComb.rotationClass_neg
/-- info: 'TopComb.rotationClass_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationClass_neg

#check TopComb.rotationCoset
/-- info: 'TopComb.rotationCoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationCoset

#check TopComb.simplyConnectedSpace_sphereTwo
/-- info: 'TopComb.simplyConnectedSpace_sphereTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_sphereTwo

#check TopComb.smul_fixed_of_mem_normalizer
/-- info: 'TopComb.smul_fixed_of_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_fixed_of_mem_normalizer

#check TopComb.surjective_circleSq
/-- info: 'TopComb.surjective_circleSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_circleSq

/-! ### `TopComb.TransformationGroups.ExercisesVOneClasses` -/

#check TopComb.RegularBundleTrivial
/-- info: 'TopComb.RegularBundleTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularBundleTrivial

#check TopComb.RegularBundleTrivial.properSpaceOver
/-- info: 'TopComb.RegularBundleTrivial.properSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularBundleTrivial.properSpaceOver

#check TopComb.SingularBundleTrivial
/-- info: 'TopComb.SingularBundleTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SingularBundleTrivial

#check TopComb.TrivialPrincipal.mapAut
/-- info: 'TopComb.TrivialPrincipal.mapAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.mapAut

#check TopComb.TrivialPrincipal.mapAutHomeomorph
/-- info: 'TopComb.TrivialPrincipal.mapAutHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.mapAutHomeomorph

#check TopComb.TrivialPrincipal.mapAutHomeomorph_apply
/-- info: 'TopComb.TrivialPrincipal.mapAutHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.mapAutHomeomorph_apply

#check TopComb.TrivialPrincipal.mapAutHomeomorph_mem
/-- info: 'TopComb.TrivialPrincipal.mapAutHomeomorph_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.mapAutHomeomorph_mem

#check TopComb.equivalent_or_of_regularBundleTrivial
/-- info: 'TopComb.equivalent_or_of_regularBundleTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_or_of_regularBundleTrivial

#check TopComb.hasEquivariantCharts_trivialRegular
/-- info: 'TopComb.hasEquivariantCharts_trivialRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_trivialRegular

#check TopComb.isProper_solidTorus
/-- info: 'TopComb.isProper_solidTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProper_solidTorus

#check TopComb.planeLineCoord_inv_rotationClass_smul
/-- info: 'TopComb.planeLineCoord_inv_rotationClass_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord_inv_rotationClass_smul

#check TopComb.trivialBundleSpaceOver
/-- info: 'TopComb.trivialBundleSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialBundleSpaceOver

#check TopComb.trivialBundleSpaceOver_proj
/-- info: 'TopComb.trivialBundleSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialBundleSpaceOver_proj

#check TopComb.regularBundleTrivial_solidTorusModel
/-- info: 'TopComb.regularBundleTrivial_solidTorusModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularBundleTrivial_solidTorusModel

#check TopComb.secondClassInvariants_solidTorus_eq
/-- info: 'TopComb.secondClassInvariants_solidTorus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassInvariants_solidTorus_eq

#check TopComb.snd_coe_top_solidTorusCollar
/-- info: 'TopComb.snd_coe_top_solidTorusCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snd_coe_top_solidTorusCollar

#check TopComb.solidTorusModel
/-- info: 'TopComb.solidTorusModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusModel

#check TopComb.solidTorusOrbitType_regular
/-- info: 'TopComb.solidTorusOrbitType_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusOrbitType_regular

#check TopComb.solidTorusSection
/-- info: 'TopComb.solidTorusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusSection

/-! ### `TopComb.TransformationGroups.ExercisesVOneSingular` -/

#check TopComb.TrivialPrincipal.homeomorph_symm_smul
/-- info: 'TopComb.TrivialPrincipal.homeomorph_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialPrincipal.homeomorph_symm_smul

#check TopComb.continuous_normalizerFrame
/-- info: 'TopComb.continuous_normalizerFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_normalizerFrame

#check TopComb.continuous_productToSingular
/-- info: 'TopComb.continuous_productToSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_productToSingular

#check TopComb.continuous_singularInvariant
/-- info: 'TopComb.continuous_singularInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_singularInvariant

#check TopComb.continuous_solidTorusQZero
/-- info: 'TopComb.continuous_solidTorusQZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_solidTorusQZero

#check TopComb.cosetInner
/-- info: 'TopComb.cosetInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetInner

#check TopComb.cosetInner_mk
/-- info: 'TopComb.cosetInner_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetInner_mk

#check TopComb.isReduction_solidTorusQ
/-- info: 'TopComb.isReduction_solidTorusQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isReduction_solidTorusQ

#check TopComb.modelLineInv_one
/-- info: 'TopComb.modelLineInv_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.modelLineInv_one

#check TopComb.normalizerFrame
/-- info: 'TopComb.normalizerFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerFrame

#check TopComb.normalizerFrame_mk
/-- info: 'TopComb.normalizerFrame_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerFrame_mk

#check TopComb.normalizerFrame_mul_inv_of_mem
/-- info: 'TopComb.normalizerFrame_mul_inv_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerFrame_mul_inv_of_mem

#check TopComb.normalizerFrame_sq
/-- info: 'TopComb.normalizerFrame_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerFrame_sq

#check TopComb.productToSingular
/-- info: 'TopComb.productToSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToSingular

#check TopComb.productToSingularFun
/-- info: 'TopComb.productToSingularFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToSingularFun

#check TopComb.productToSingularFun_smul
/-- info: 'TopComb.productToSingularFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToSingularFun_smul

#check TopComb.productToSingular_smul
/-- info: 'TopComb.productToSingular_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToSingular_smul

#check TopComb.proj_solidTorusQZero
/-- info: 'TopComb.proj_solidTorusQZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_solidTorusQZero

#check TopComb.regularTopProj_smul_solidTorusTop
/-- info: 'TopComb.regularTopProj_smul_solidTorusTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopProj_smul_solidTorusTop

#check TopComb.singularBundleTrivial_solidTorusModel_zero
/-- info: 'TopComb.singularBundleTrivial_solidTorusModel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularBundleTrivial_solidTorusModel_zero

#check TopComb.singularInvariant
/-- info: 'TopComb.singularInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularInvariant

#check TopComb.singularInvariantFun
/-- info: 'TopComb.singularInvariantFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularInvariantFun

#check TopComb.singularInvariantFun_smul
/-- info: 'TopComb.singularInvariantFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularInvariantFun_smul

#check TopComb.singularInvariant_mk
/-- info: 'TopComb.singularInvariant_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularInvariant_mk

#check TopComb.singularPart_solidTorusModel_equivalent
/-- info: 'TopComb.singularPart_solidTorusModel_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularPart_solidTorusModel_equivalent

#check TopComb.solidTorusCoord
/-- info: 'TopComb.solidTorusCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusCoord

#check TopComb.solidTorusCoord_smul
/-- info: 'TopComb.solidTorusCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusCoord_smul

#check TopComb.solidTorusQ
/-- info: 'TopComb.solidTorusQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusQ

#check TopComb.solidTorusQZero
/-- info: 'TopComb.solidTorusQZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusQZero

#check TopComb.solidTorusSection_apply
/-- info: 'TopComb.solidTorusSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusSection_apply

#check TopComb.solidTorusSingular
/-- info: 'TopComb.solidTorusSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusSingular

#check TopComb.solidTorusSingular_proj
/-- info: 'TopComb.solidTorusSingular_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusSingular_proj

#check TopComb.solidTorusTop
/-- info: 'TopComb.solidTorusTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusTop

/-! ### `TopComb.TransformationGroups.ExercisesVOneTwisted` -/

#check TopComb.RegularBundleTrivial.of_equivalent
/-- info: 'TopComb.RegularBundleTrivial.of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularBundleTrivial.of_equivalent

#check TopComb.SingularBundleTrivial.of_equivalent
/-- info: 'TopComb.SingularBundleTrivial.of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SingularBundleTrivial.of_equivalent

#check TopComb.conj_smul_eq_of_smul_eq
/-- info: 'TopComb.conj_smul_eq_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_smul_eq_of_smul_eq

#check TopComb.continuous_productSection
/-- info: 'TopComb.continuous_productSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_productSection

#check TopComb.equivalent_solidTorusModel_iff
/-- info: 'TopComb.equivalent_solidTorusModel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_solidTorusModel_iff

#check TopComb.inner_sq_of_fixed
/-- info: 'TopComb.inner_sq_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sq_of_fixed

#check TopComb.modelLineInv_boundaryPow_eq
/-- info: 'TopComb.modelLineInv_boundaryPow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.modelLineInv_boundaryPow_eq

#check TopComb.mul_sq_eq_of_sq_eq_one
/-- info: 'TopComb.mul_sq_eq_of_sq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_sq_eq_of_sq_eq_one

#check TopComb.normalizerFrame_sq_of_mem
/-- info: 'TopComb.normalizerFrame_sq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerFrame_sq_of_mem

#check TopComb.not_equivalent_solidTorusModel_zero_one
/-- info: 'TopComb.not_equivalent_solidTorusModel_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_equivalent_solidTorusModel_zero_one

#check TopComb.not_singularBundleTrivial_solidTorusModel_one
/-- info: 'TopComb.not_singularBundleTrivial_solidTorusModel_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_singularBundleTrivial_solidTorusModel_one

#check TopComb.productSection
/-- info: 'TopComb.productSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productSection

#check TopComb.singularInvariant_sq_of_fixed
/-- info: 'TopComb.singularInvariant_sq_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularInvariant_sq_of_fixed

#check TopComb.smul_mk_one_solidTorusQ
/-- info: 'TopComb.smul_mk_one_solidTorusQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mk_one_solidTorusQ

#check TopComb.smul_productSection
/-- info: 'TopComb.smul_productSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_productSection

#check TopComb.smul_sigmaE0_fixed_of_fixed
/-- info: 'TopComb.smul_sigmaE0_fixed_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_sigmaE0_fixed_of_fixed

/-! ### `TopComb.TransformationGroups.ExercisesVOneMonodromy` -/

#check TopComb.TwistedPrincipal
/-- info: 'TopComb.TwistedPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedPrincipal

#check TopComb.TwistedPrincipal.instContinuousSMul
/-- info: 'TopComb.TwistedPrincipal.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedPrincipal.instContinuousSMul

#check TopComb.TwistedPrincipal.instMulAction
/-- info: 'TopComb.TwistedPrincipal.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedPrincipal.instMulAction

#check TopComb.TwistedPrincipal.instSMul
/-- info: 'TopComb.TwistedPrincipal.instSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedPrincipal.instSMul

#check TopComb.circleSqrt
/-- info: 'TopComb.circleSqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleSqrt

#check TopComb.circleSqrt_sq
/-- info: 'TopComb.circleSqrt_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleSqrt_sq

#check TopComb.circle_ne_neg
/-- info: 'TopComb.circle_ne_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_ne_neg

#check TopComb.coe_smul_twistedPrincipal
/-- info: 'TopComb.coe_smul_twistedPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_smul_twistedPrincipal

#check TopComb.continuousAt_circleSqrt
/-- info: 'TopComb.continuousAt_circleSqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_circleSqrt

#check TopComb.continuous_planeDet
/-- info: 'TopComb.continuous_planeDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_planeDet

#check TopComb.continuous_planeSign
/-- info: 'TopComb.continuous_planeSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_planeSign

#check TopComb.continuous_regularNeg
/-- info: 'TopComb.continuous_regularNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_regularNeg

#check TopComb.continuous_regularSq
/-- info: 'TopComb.continuous_regularSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_regularSq

#check TopComb.continuous_twistedPrincipalProj
/-- info: 'TopComb.continuous_twistedPrincipalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistedPrincipalProj

#check TopComb.continuous_twistedRe
/-- info: 'TopComb.continuous_twistedRe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistedRe

#check TopComb.eq_one_of_smul_twisted
/-- info: 'TopComb.eq_one_of_smul_twisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_smul_twisted

#check TopComb.eq_or_eq_regularNeg
/-- info: 'TopComb.eq_or_eq_regularNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_or_eq_regularNeg

#check TopComb.exists_rotationClass_eq_of_sign
/-- info: 'TopComb.exists_rotationClass_eq_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rotationClass_eq_of_sign

#check TopComb.flipClass
/-- info: 'TopComb.flipClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipClass

#check TopComb.flipClass_inv
/-- info: 'TopComb.flipClass_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipClass_inv

#check TopComb.flipClass_mul_self
/-- info: 'TopComb.flipClass_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipClass_mul_self

#check TopComb.flipElt
/-- info: 'TopComb.flipElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipElt

#check TopComb.hasEquivariantCharts_twistedPrincipal
/-- info: 'TopComb.hasEquivariantCharts_twistedPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_twistedPrincipal

#check TopComb.inner_mul_smul_sigmaE0
/-- info: 'TopComb.inner_mul_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_mul_smul_sigmaE0

#check TopComb.inner_mul_smul_sigmaE1
/-- info: 'TopComb.inner_mul_smul_sigmaE1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_mul_smul_sigmaE1

#check TopComb.instT2SpaceTwistedPrincipal
/-- info: 'TopComb.instT2SpaceTwistedPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instT2SpaceTwistedPrincipal

#check TopComb.instTopologicalSpaceTwistedPrincipal
/-- info: 'TopComb.instTopologicalSpaceTwistedPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instTopologicalSpaceTwistedPrincipal

#check TopComb.mem_regular_of_fst
/-- info: 'TopComb.mem_regular_of_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_regular_of_fst

#check TopComb.planeDet
/-- info: 'TopComb.planeDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeDet

#check TopComb.planeDet_circleRotation
/-- info: 'TopComb.planeDet_circleRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeDet_circleRotation

#check TopComb.planeDet_mul
/-- info: 'TopComb.planeDet_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeDet_mul

#check TopComb.planeDet_of_mem
/-- info: 'TopComb.planeDet_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeDet_of_mem

#check TopComb.planeDet_planeFlip
/-- info: 'TopComb.planeDet_planeFlip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeDet_planeFlip

#check TopComb.planeDet_sq
/-- info: 'TopComb.planeDet_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeDet_sq

#check TopComb.planeSign
/-- info: 'TopComb.planeSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign

#check TopComb.planeSign_eq_or
/-- info: 'TopComb.planeSign_eq_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_eq_or

#check TopComb.planeSign_flipClass
/-- info: 'TopComb.planeSign_flipClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_flipClass

#check TopComb.planeSign_inv
/-- info: 'TopComb.planeSign_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_inv

#check TopComb.planeSign_mk
/-- info: 'TopComb.planeSign_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_mk

#check TopComb.planeSign_mul
/-- info: 'TopComb.planeSign_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_mul

#check TopComb.planeSign_ne_zero
/-- info: 'TopComb.planeSign_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_ne_zero

#check TopComb.planeSign_one
/-- info: 'TopComb.planeSign_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_one

#check TopComb.planeSign_rotationClass
/-- info: 'TopComb.planeSign_rotationClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_rotationClass

#check TopComb.planeSign_twistedSMulFun
/-- info: 'TopComb.planeSign_twistedSMulFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_twistedSMulFun

#check TopComb.regularNeg
/-- info: 'TopComb.regularNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularNeg

#check TopComb.regularNeg_ne
/-- info: 'TopComb.regularNeg_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularNeg_ne

#check TopComb.regularNeg_regularNeg
/-- info: 'TopComb.regularNeg_regularNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularNeg_regularNeg

#check TopComb.regularSq
/-- info: 'TopComb.regularSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularSq

#check TopComb.regularSq_regularNeg
/-- info: 'TopComb.regularSq_regularNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularSq_regularNeg

#check TopComb.twistedPrincipalProj
/-- info: 'TopComb.twistedPrincipalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedPrincipalProj

#check TopComb.twistedPrincipalProj_smul
/-- info: 'TopComb.twistedPrincipalProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedPrincipalProj_smul

#check TopComb.twistedRe
/-- info: 'TopComb.twistedRe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRe

#check TopComb.twistedRe_self_eq
/-- info: 'TopComb.twistedRe_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRe_self_eq

#check TopComb.twistedRe_smul
/-- info: 'TopComb.twistedRe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRe_smul

#check TopComb.twistedSMulFun
/-- info: 'TopComb.twistedSMulFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSMulFun

#check TopComb.twistedSMulFun_of_neg
/-- info: 'TopComb.twistedSMulFun_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSMulFun_of_neg

#check TopComb.twistedSMulFun_of_pos
/-- info: 'TopComb.twistedSMulFun_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSMulFun_of_pos

#check TopComb.twistedTrans
/-- info: 'TopComb.twistedTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedTrans

#check TopComb.twistedTrans_smul
/-- info: 'TopComb.twistedTrans_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedTrans_smul

/-! ### `TopComb.TransformationGroups.ExercisesVOneMonodromyHalves` -/

#check TopComb.HalfParam
/-- info: 'TopComb.HalfParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfParam

#check TopComb.abs_half_le
/-- info: 'TopComb.abs_half_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.abs_half_le

#check TopComb.ballCentre
/-- info: 'TopComb.ballCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballCentre

#check TopComb.ballHomotopy
/-- info: 'TopComb.ballHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballHomotopy

#check TopComb.ballHomotopy_seamMinus
/-- info: 'TopComb.ballHomotopy_seamMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballHomotopy_seamMinus

#check TopComb.ballHomotopy_seamPlus
/-- info: 'TopComb.ballHomotopy_seamPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballHomotopy_seamPlus

#check TopComb.solidBallScale
/-- info: 'TopComb.solidBallScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidBallScale

#check TopComb.coe_halfPoint
/-- info: 'TopComb.coe_halfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_halfPoint

#check TopComb.coe_nn_smul_fixed
/-- info: 'TopComb.coe_nn_smul_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_nn_smul_fixed

#check TopComb.compactSpace_normalizerQuotient_two
/-- info: 'TopComb.compactSpace_normalizerQuotient_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_normalizerQuotient_two

#check TopComb.continuous_ballHomotopy
/-- info: 'TopComb.continuous_ballHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ballHomotopy

#check TopComb.continuous_halfEmb
/-- info: 'TopComb.continuous_halfEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_halfEmb

#check TopComb.continuous_halfPoint
/-- info: 'TopComb.continuous_halfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_halfPoint

#check TopComb.eq_of_nn_smul_eq
/-- info: 'TopComb.eq_of_nn_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_nn_smul_eq

#check TopComb.eq_seam_of_halfEmb_eq
/-- info: 'TopComb.eq_seam_of_halfEmb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_seam_of_halfEmb_eq

#check TopComb.equivalent_of_halfSections
/-- info: 'TopComb.equivalent_of_halfSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_of_halfSections

#check TopComb.exists_continuous_smul_eq
/-- info: 'TopComb.exists_continuous_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuous_smul_eq

#check TopComb.exists_equivariantMap_of_halfSection
/-- info: 'TopComb.exists_equivariantMap_of_halfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_of_halfSection

#check TopComb.exists_halfSection
/-- info: 'TopComb.exists_halfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_halfSection

#check TopComb.exists_halfSections_normal
/-- info: 'TopComb.exists_halfSections_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_halfSections_normal

#check TopComb.exists_nn_smul_eq
/-- info: 'TopComb.exists_nn_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nn_smul_eq

#check TopComb.exists_smul_eq_of_spaceOver_proj
/-- info: 'TopComb.exists_smul_eq_of_spaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_spaceOver_proj

#check TopComb.fixedMapOfEquiv
/-- info: 'TopComb.fixedMapOfEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMapOfEquiv

#check TopComb.fixedMapOfEquiv_smul
/-- info: 'TopComb.fixedMapOfEquiv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMapOfEquiv_smul

#check TopComb.halfEmb
/-- info: 'TopComb.halfEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfEmb

#check TopComb.halfEmb_eq_iff
/-- info: 'TopComb.halfEmb_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfEmb_eq_iff

#check TopComb.halfEmb_seamMinus
/-- info: 'TopComb.halfEmb_seamMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfEmb_seamMinus

#check TopComb.halfEmb_seamPlus
/-- info: 'TopComb.halfEmb_seamPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfEmb_seamPlus

#check TopComb.halfPoint
/-- info: 'TopComb.halfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfPoint

#check TopComb.halfPoint_neg_one
/-- info: 'TopComb.halfPoint_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfPoint_neg_one

#check TopComb.halfPoint_one
/-- info: 'TopComb.halfPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfPoint_one

#check TopComb.hereditarilyParacompact_halfParam
/-- info: 'TopComb.hereditarilyParacompact_halfParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hereditarilyParacompact_halfParam

#check TopComb.im_halfPoint
/-- info: 'TopComb.im_halfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.im_halfPoint

#check TopComb.injective_halfEmb
/-- info: 'TopComb.injective_halfEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_halfEmb

#check TopComb.instCompactSpaceHalfParam
/-- info: 'TopComb.instCompactSpaceHalfParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instCompactSpaceHalfParam

#check TopComb.instContractibleSpaceHalfParam
/-- info: 'TopComb.instContractibleSpaceHalfParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instContractibleSpaceHalfParam

#check TopComb.instPreconnectedSpaceHalfParam
/-- info: 'TopComb.instPreconnectedSpaceHalfParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instPreconnectedSpaceHalfParam

#check TopComb.isClosedEmbedding_halfEmb
/-- info: 'TopComb.isClosedEmbedding_halfEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_halfEmb

#check TopComb.isClosed_range_halfEmb
/-- info: 'TopComb.isClosed_range_halfEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_range_halfEmb

#check TopComb.isOrbitOfType_of_spaceOver
/-- info: 'TopComb.isOrbitOfType_of_spaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitOfType_of_spaceOver

#check TopComb.mem_regular_of_mem_ball
/-- info: 'TopComb.mem_regular_of_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_regular_of_mem_ball

#check TopComb.planeSign_eq_of_preconnected
/-- info: 'TopComb.planeSign_eq_of_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_eq_of_preconnected

#check TopComb.planeSign_mul_eq_of_equivalent
/-- info: 'TopComb.planeSign_mul_eq_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_mul_eq_of_equivalent

#check TopComb.planeSign_sq
/-- info: 'TopComb.planeSign_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSign_sq

#check TopComb.proj_nn_smul
/-- info: 'TopComb.proj_nn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_nn_smul

#check TopComb.range_halfEmb
/-- info: 'TopComb.range_halfEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_halfEmb

#check TopComb.range_halfEmb_union
/-- info: 'TopComb.range_halfEmb_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_halfEmb_union

#check TopComb.re_halfPoint
/-- info: 'TopComb.re_halfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.re_halfPoint

#check TopComb.rotationClass_one
/-- info: 'TopComb.rotationClass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotationClass_one

#check TopComb.seamMinus
/-- info: 'TopComb.seamMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.seamMinus

#check TopComb.seamMinusMap
/-- info: 'TopComb.seamMinusMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.seamMinusMap

#check TopComb.seamPlus
/-- info: 'TopComb.seamPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.seamPlus

#check TopComb.seamPlusMap
/-- info: 'TopComb.seamPlusMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.seamPlusMap

/-! ### `TopComb.TransformationGroups.ExercisesVOneMonodromyRegular` -/

#check TopComb.RegularBundleTwisted
/-- info: 'TopComb.RegularBundleTwisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularBundleTwisted

#check TopComb.RegularBundleTwisted.of_equivalent
/-- info: 'TopComb.RegularBundleTwisted.of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularBundleTwisted.of_equivalent

#check TopComb.coe_cosetPointFixed
/-- info: 'TopComb.coe_cosetPointFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_cosetPointFixed

#check TopComb.continuous_sqrtHalf
/-- info: 'TopComb.continuous_sqrtHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sqrtHalf

#check TopComb.continuous_twistedHalfPoint
/-- info: 'TopComb.continuous_twistedHalfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistedHalfPoint

#check TopComb.cosetPointFixed
/-- info: 'TopComb.cosetPointFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetPointFixed

#check TopComb.fixedBalancedSMul
/-- info: 'TopComb.fixedBalancedSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedBalancedSMul

#check TopComb.flipClass_smul_twistedHalfPoint
/-- info: 'TopComb.flipClass_smul_twistedHalfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipClass_smul_twistedHalfPoint

#check TopComb.flipClass_smul_twistedHalfSection
/-- info: 'TopComb.flipClass_smul_twistedHalfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipClass_smul_twistedHalfSection

#check TopComb.nn_smul_cosetPointFixed
/-- info: 'TopComb.nn_smul_cosetPointFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nn_smul_cosetPointFixed

#check TopComb.not_equivalent_trivial_twistedRegularSpaceOver
/-- info: 'TopComb.not_equivalent_trivial_twistedRegularSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_equivalent_trivial_twistedRegularSpaceOver

#check TopComb.not_regularBundleTrivial_and_twisted
/-- info: 'TopComb.not_regularBundleTrivial_and_twisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_regularBundleTrivial_and_twisted

#check TopComb.proj_trivialHalfSection
/-- info: 'TopComb.proj_trivialHalfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_trivialHalfSection

#check TopComb.proj_twistedHalfSection
/-- info: 'TopComb.proj_twistedHalfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_twistedHalfSection

#check TopComb.regularBundleTrivial_or_twisted
/-- info: 'TopComb.regularBundleTrivial_or_twisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularBundleTrivial_or_twisted

#check TopComb.solidTorusOrbitType_regular'
/-- info: 'TopComb.solidTorusOrbitType_regular'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solidTorusOrbitType_regular'

#check TopComb.sqrtHalf
/-- info: 'TopComb.sqrtHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqrtHalf

#check TopComb.sqrtHalf_neg_one
/-- info: 'TopComb.sqrtHalf_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqrtHalf_neg_one

#check TopComb.sqrtHalf_one
/-- info: 'TopComb.sqrtHalf_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqrtHalf_one

#check TopComb.sqrtHalf_sq
/-- info: 'TopComb.sqrtHalf_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqrtHalf_sq

#check TopComb.trivialHalfSection
/-- info: 'TopComb.trivialHalfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialHalfSection

#check TopComb.trivialHalfSection_seamMinus
/-- info: 'TopComb.trivialHalfSection_seamMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialHalfSection_seamMinus

#check TopComb.trivialHalfSection_seamPlus
/-- info: 'TopComb.trivialHalfSection_seamPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialHalfSection_seamPlus

#check TopComb.trivialRegularSpaceOver
/-- info: 'TopComb.trivialRegularSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialRegularSpaceOver

#check TopComb.twistedHalfPoint
/-- info: 'TopComb.twistedHalfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedHalfPoint

#check TopComb.twistedHalfPoint_seamPlus
/-- info: 'TopComb.twistedHalfPoint_seamPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedHalfPoint_seamPlus

#check TopComb.twistedHalfSection
/-- info: 'TopComb.twistedHalfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedHalfSection

#check TopComb.twistedHalfSection_seamPlus
/-- info: 'TopComb.twistedHalfSection_seamPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedHalfSection_seamPlus

#check TopComb.twistedPrincipalProj_twistedHalfPoint
/-- info: 'TopComb.twistedPrincipalProj_twistedHalfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedPrincipalProj_twistedHalfPoint

#check TopComb.twistedRegularSpaceOver
/-- info: 'TopComb.twistedRegularSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedRegularSpaceOver

/-! ### `TopComb.TransformationGroups.ExercisesVOneMonodromySections` -/

#check TopComb.RegularBundleTwisted.properSpaceOver
/-- info: 'TopComb.RegularBundleTwisted.properSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularBundleTwisted.properSpaceOver

#check TopComb.antiHomotopyMap
/-- info: 'TopComb.antiHomotopyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antiHomotopyMap

#check TopComb.antiHomotopyMap_neg
/-- info: 'TopComb.antiHomotopyMap_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antiHomotopyMap_neg

#check TopComb.balancedProj_mk_twistedTopPoint
/-- info: 'TopComb.balancedProj_mk_twistedTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_mk_twistedTopPoint

#check TopComb.balancedProj_twistedLift
/-- info: 'TopComb.balancedProj_twistedLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_twistedLift

#check TopComb.boundarySq
/-- info: 'TopComb.boundarySq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundarySq

#check TopComb.boundarySqProd
/-- info: 'TopComb.boundarySqProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundarySqProd

#check TopComb.boundarySq_neg
/-- info: 'TopComb.boundarySq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundarySq_neg

#check TopComb.circle_exp_int_mul_pi
/-- info: 'TopComb.circle_exp_int_mul_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_exp_int_mul_pi

#check TopComb.circle_exp_pi
/-- info: 'TopComb.circle_exp_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_exp_pi

#check TopComb.continuous_sectionCoordFun
/-- info: 'TopComb.continuous_sectionCoordFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sectionCoordFun

#check TopComb.continuous_twistedTopPoint
/-- info: 'TopComb.continuous_twistedTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistedTopPoint

#check TopComb.eq_one_of_smul_regularTop_twisted
/-- info: 'TopComb.eq_one_of_smul_regularTop_twisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_smul_regularTop_twisted

#check TopComb.eq_one_of_smul_twistedTopPoint
/-- info: 'TopComb.eq_one_of_smul_twistedTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_smul_twistedTopPoint

#check TopComb.eq_or_eq_neg_of_boundarySq_eq
/-- info: 'TopComb.eq_or_eq_neg_of_boundarySq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_or_eq_neg_of_boundarySq_eq

#check TopComb.equivalent_or_of_regularBundleTwisted
/-- info: 'TopComb.equivalent_or_of_regularBundleTwisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_or_of_regularBundleTwisted

#check TopComb.existsUnique_sectionCoord
/-- info: 'TopComb.existsUnique_sectionCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_sectionCoord

#check TopComb.exists_antiLift
/-- info: 'TopComb.exists_antiLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_antiLift

#check TopComb.exists_smul_eq_twisted
/-- info: 'TopComb.exists_smul_eq_twisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_twisted

#check TopComb.exists_smul_twistedTopPoint_eq
/-- info: 'TopComb.exists_smul_twistedTopPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_twistedTopPoint_eq

#check TopComb.factorsThrough_twistedLiftPre
/-- info: 'TopComb.factorsThrough_twistedLiftPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.factorsThrough_twistedLiftPre

#check TopComb.flipClass_smul_lineInv
/-- info: 'TopComb.flipClass_smul_lineInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipClass_smul_lineInv

#check TopComb.frameCoord_flipElt_mul
/-- info: 'TopComb.frameCoord_flipElt_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameCoord_flipElt_mul

#check TopComb.isQuotientMap_boundarySqProd
/-- info: 'TopComb.isQuotientMap_boundarySqProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_boundarySqProd

#check TopComb.planeLineCoord_flipClass_smul
/-- info: 'TopComb.planeLineCoord_flipClass_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeLineCoord_flipClass_smul

#check TopComb.modelLineInv_sectionCoord
/-- info: 'TopComb.modelLineInv_sectionCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.modelLineInv_sectionCoord

#check TopComb.mk_lineInv_twistedTopPoint_neg
/-- info: 'TopComb.mk_lineInv_twistedTopPoint_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_lineInv_twistedTopPoint_neg

#check TopComb.neg_one_inv_circle
/-- info: 'TopComb.neg_one_inv_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_inv_circle

#check TopComb.one_inv_circle
/-- info: 'TopComb.one_inv_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_inv_circle

#check TopComb.regularBundleTwisted_twistedModel
/-- info: 'TopComb.regularBundleTwisted_twistedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularBundleTwisted_twistedModel

#check TopComb.regularTopProj_twistedTopPoint
/-- info: 'TopComb.regularTopProj_twistedTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopProj_twistedTopPoint

#check TopComb.secondClassInvariants_twisted_eq
/-- info: 'TopComb.secondClassInvariants_twisted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassInvariants_twisted_eq

#check TopComb.sectionClasses_twisted_eq
/-- info: 'TopComb.sectionClasses_twisted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionClasses_twisted_eq

#check TopComb.sectionCoord
/-- info: 'TopComb.sectionCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionCoord

#check TopComb.sectionCoordFun
/-- info: 'TopComb.sectionCoordFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionCoordFun

#check TopComb.sectionCoordFun_eq
/-- info: 'TopComb.sectionCoordFun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionCoordFun_eq

#check TopComb.sectionCoordFun_spec
/-- info: 'TopComb.sectionCoordFun_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionCoordFun_spec

#check TopComb.sectionCoord_neg
/-- info: 'TopComb.sectionCoord_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionCoord_neg

#check TopComb.sectionSetoid_twistedConstSection
/-- info: 'TopComb.sectionSetoid_twistedConstSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionSetoid_twistedConstSection

#check TopComb.surjective_boundarySq
/-- info: 'TopComb.surjective_boundarySq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_boundarySq

#check TopComb.t2Space_twistedEta
/-- info: 'TopComb.t2Space_twistedEta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_twistedEta

#check TopComb.twistedConstMap
/-- info: 'TopComb.twistedConstMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedConstMap

#check TopComb.twistedConstSection
/-- info: 'TopComb.twistedConstSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedConstSection

#check TopComb.twistedConstSection_apply
/-- info: 'TopComb.twistedConstSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedConstSection_apply

#check TopComb.twistedLift
/-- info: 'TopComb.twistedLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedLift

#check TopComb.twistedLiftPre
/-- info: 'TopComb.twistedLiftPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedLiftPre

#check TopComb.twistedLift_apply
/-- info: 'TopComb.twistedLift_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedLift_apply

#check TopComb.twistedModel
/-- info: 'TopComb.twistedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedModel

#check TopComb.twistedTopPoint
/-- info: 'TopComb.twistedTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedTopPoint

#check TopComb.twistedTopPoint_neg
/-- info: 'TopComb.twistedTopPoint_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedTopPoint_neg

/-! ### `TopComb.TransformationGroups.ExercisesVOneMonodromySingular` -/

#check TopComb.circleRotation_quarterTurn_smul_sigmaE0
/-- info: 'TopComb.circleRotation_quarterTurn_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotation_quarterTurn_smul_sigmaE0

#check TopComb.coe_flipS
/-- info: 'TopComb.coe_flipS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_flipS

#check TopComb.coe_reflS
/-- info: 'TopComb.coe_reflS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_reflS

#check TopComb.continuous_productToPlus
/-- info: 'TopComb.continuous_productToPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_productToPlus

#check TopComb.continuous_twistedQMinus
/-- info: 'TopComb.continuous_twistedQMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistedQMinus

#check TopComb.continuous_twistedQPlus
/-- info: 'TopComb.continuous_twistedQPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_twistedQPlus

#check TopComb.cosetInner_mul_self_of_fixed
/-- info: 'TopComb.cosetInner_mul_self_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetInner_mul_self_of_fixed

#check TopComb.cosetInner_reflSInv_smul
/-- info: 'TopComb.cosetInner_reflSInv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetInner_reflSInv_smul

#check TopComb.eq_one_of_smul_twistedQ
/-- info: 'TopComb.eq_one_of_smul_twistedQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_smul_twistedQ

#check TopComb.existsUnique_minusCoord
/-- info: 'TopComb.existsUnique_minusCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_minusCoord

#check TopComb.exists_smul_twistedQMinus_eq
/-- info: 'TopComb.exists_smul_twistedQMinus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_twistedQMinus_eq

#check TopComb.factorsThrough_plusSectionPre
/-- info: 'TopComb.factorsThrough_plusSectionPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.factorsThrough_plusSectionPre

#check TopComb.flipS
/-- info: 'TopComb.flipS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipS

#check TopComb.flipS_inv_smul
/-- info: 'TopComb.flipS_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipS_inv_smul

#check TopComb.flipS_smul
/-- info: 'TopComb.flipS_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipS_smul

#check TopComb.im_quarterTurn
/-- info: 'TopComb.im_quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.im_quarterTurn

#check TopComb.isReduction_twistedQ
/-- info: 'TopComb.isReduction_twistedQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isReduction_twistedQ

#check TopComb.mk_coe_eq_smul_one
/-- info: 'TopComb.mk_coe_eq_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_coe_eq_smul_one

#check TopComb.mk_twistedQMinus_neg
/-- info: 'TopComb.mk_twistedQMinus_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_twistedQMinus_neg

#check TopComb.not_singularBundleTrivial_twistedModel_neg_one
/-- info: 'TopComb.not_singularBundleTrivial_twistedModel_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_singularBundleTrivial_twistedModel_neg_one

#check TopComb.planeFlip_mem_one
/-- info: 'TopComb.planeFlip_mem_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeFlip_mem_one

#check TopComb.plusSection
/-- info: 'TopComb.plusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusSection

#check TopComb.plusSectionPre
/-- info: 'TopComb.plusSectionPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusSectionPre

#check TopComb.plusSection_apply
/-- info: 'TopComb.plusSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusSection_apply

#check TopComb.plusSection_smul
/-- info: 'TopComb.plusSection_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusSection_smul

#check TopComb.plusSection_smul_boundarySq
/-- info: 'TopComb.plusSection_smul_boundarySq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusSection_smul_boundarySq

#check TopComb.productPair_smul
/-- info: 'TopComb.productPair_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productPair_smul

#check TopComb.productToPlus
/-- info: 'TopComb.productToPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToPlus

#check TopComb.productToPlusFun
/-- info: 'TopComb.productToPlusFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToPlusFun

#check TopComb.productToPlusFun_smul
/-- info: 'TopComb.productToPlusFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToPlusFun_smul

#check TopComb.productToPlus_smul
/-- info: 'TopComb.productToPlus_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToPlus_smul

#check TopComb.quarterTurn
/-- info: 'TopComb.quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quarterTurn

#check TopComb.quarterTurn_sq
/-- info: 'TopComb.quarterTurn_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quarterTurn_sq

#check TopComb.re_quarterTurn
/-- info: 'TopComb.re_quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.re_quarterTurn

#check TopComb.reflElt
/-- info: 'TopComb.reflElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflElt

#check TopComb.reflElt_inv_smul_sigmaE0
/-- info: 'TopComb.reflElt_inv_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflElt_inv_smul_sigmaE0

#check TopComb.reflElt_mem
/-- info: 'TopComb.reflElt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflElt_mem

#check TopComb.reflElt_smul_sigmaE0
/-- info: 'TopComb.reflElt_smul_sigmaE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflElt_smul_sigmaE0

#check TopComb.reflS
/-- info: 'TopComb.reflS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflS

#check TopComb.reflSInv
/-- info: 'TopComb.reflSInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflSInv

#check TopComb.reflS_inv
/-- info: 'TopComb.reflS_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflS_inv

#check TopComb.regularTopProj_smul_twistedTopPoint
/-- info: 'TopComb.regularTopProj_smul_twistedTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularTopProj_smul_twistedTopPoint

#check TopComb.singularBundleTrivial_twistedModel_one
/-- info: 'TopComb.singularBundleTrivial_twistedModel_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularBundleTrivial_twistedModel_one

#check TopComb.singularPart_twistedModel_equivalent
/-- info: 'TopComb.singularPart_twistedModel_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularPart_twistedModel_equivalent

#check TopComb.smul_mk_one_twistedQ
/-- info: 'TopComb.smul_mk_one_twistedQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mk_one_twistedQ

#check TopComb.t2Space_cosetOne
/-- info: 'TopComb.t2Space_cosetOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_cosetOne

#check TopComb.twistedQ
/-- info: 'TopComb.twistedQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedQ

#check TopComb.twistedQMinus
/-- info: 'TopComb.twistedQMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedQMinus

#check TopComb.twistedQMinus_neg
/-- info: 'TopComb.twistedQMinus_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedQMinus_neg

#check TopComb.twistedQPlus
/-- info: 'TopComb.twistedQPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedQPlus

#check TopComb.twistedQPlus_neg
/-- info: 'TopComb.twistedQPlus_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedQPlus_neg

#check TopComb.twistedSingular
/-- info: 'TopComb.twistedSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSingular

#check TopComb.twistedSingular_proj
/-- info: 'TopComb.twistedSingular_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSingular_proj

#check TopComb.twistedSingular_proj_plusSection
/-- info: 'TopComb.twistedSingular_proj_plusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSingular_proj_plusSection

#check TopComb.twistedSingular_proj_plusSection_boundarySq
/-- info: 'TopComb.twistedSingular_proj_plusSection_boundarySq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSingular_proj_plusSection_boundarySq

/-! ### `TopComb.TransformationGroups.ExercisesVOneMonodromyClasses` -/

#check TopComb.card_sectionClasses_twisted
/-- info: 'TopComb.card_sectionClasses_twisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_sectionClasses_twisted

#check TopComb.equivalent_solidTorusModels_iff
/-- info: 'TopComb.equivalent_solidTorusModels_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_solidTorusModels_iff

#check TopComb.not_regularBundleTrivial_twistedModel
/-- info: 'TopComb.not_regularBundleTrivial_twistedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_regularBundleTrivial_twistedModel

#check TopComb.sectionClasses_twisted_ne
/-- info: 'TopComb.sectionClasses_twisted_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionClasses_twisted_ne
