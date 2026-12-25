module

import TopComb.StageTangent.OperatorParts
import TopComb.StageTangent.CircleBundles
import TopComb.StageTangent.StageExtension
import TopComb.StageTangent.StageWeights
import TopComb.StageTangent.HalfClasses
import TopComb.StageTangent.RealRepresentations
import TopComb.StageTangent.TangentModels
import TopComb.StageTangent.VerticalDerivative
import TopComb.StageTangent.TangentTubes
import TopComb.StageTangent.LocalClass
import TopComb.StageTangent.PolynomialGrading
import TopComb.StageTangent.LiftedClass
import TopComb.StageTangent.LogCoefficients
import TopComb.StageTangent.AlmostParallelizable

/-! # Axiom audit of the library: tangent bundles of circle actions at a finite stage

Checks that the results of `TopComb/StageTangent/` on the complexified tangent bundle of a circle
action, its extension to a finite stage of the Borel construction and the local classes of fixed
sets depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/StageTangent.lean`. -/

/-- info: 'TopComb.StageTangent.IsPart.comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.IsPart.comm

/-- info: 'TopComb.StageTangent.mem_fiber_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.mem_fiber_compress

/-- info: 'TopComb.StageTangent.apply_mem_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.apply_mem_compress

/-- info: 'TopComb.StageTangent.polyOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polyOf_eq

/-- info: 'TopComb.StageTangent.polyOf_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polyOf_fiberMap

/-- info: 'TopComb.StageTangent.evenMap_id_toRingHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.evenMap_id_toRingHom

/-- info: 'TopComb.StageTangent.polyOf_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polyOf_congr

/-- info: 'TopComb.StageTangent.polyOf_conjugation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polyOf_conjugation

/-- info: 'TopComb.StageTangent.hasRank_of_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.hasRank_of_compress

/-- info: 'TopComb.StageTangent.polyOf_eq_prod_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polyOf_eq_prod_compress

/-- info: 'TopComb.StageTangent.weightOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.weightOp_apply

/-- info: 'TopComb.StageTangent.weightOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.weightOp_mul

/-- info: 'TopComb.StageTangent.weightOp_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.weightOp_one

/-- info: 'TopComb.StageTangent.coordProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coordProj_apply

/-- info: 'TopComb.StageTangent.coordProj_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coordProj_apply_mem

/-- info: 'TopComb.StageTangent.coordProj_apply_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coordProj_apply_notMem

/-- info: 'TopComb.StageTangent.coordProj_coordProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coordProj_coordProj

/-- info: 'TopComb.StageTangent.coordProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coordProj_idem

/-- info: 'TopComb.StageTangent.inner_coordProj_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.inner_coordProj_left

/-- info: 'TopComb.StageTangent.coordProj_weightOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coordProj_weightOp

/-- info: 'TopComb.StageTangent.coordProj_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coordProj_eq_self_iff

/-- info: 'TopComb.StageTangent.zpow_exp_one_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.zpow_exp_one_injective

/-- info: 'TopComb.StageTangent.eq_zero_of_weightOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.eq_zero_of_weightOp

/-- info: 'TopComb.StageTangent.CircleBundle.smul_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.smul_mem_iff

/-- info: 'TopComb.StageTangent.CircleBundle.IsSplit.isPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.IsSplit.isPart

/-- info: 'TopComb.StageTangent.CircleBundle.IsSplit.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.IsSplit.pullback

/-- info: 'TopComb.StageTangent.CircleBundle.mem_fiber_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.mem_fiber_part

/-- info: 'TopComb.StageTangent.CircleBundle.coordProj_mem_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.coordProj_mem_part

/-- info: 'TopComb.StageTangent.CircleBundle.pullback_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.pullback_part

/-- info: 'TopComb.StageTangent.CircleBundle.isSplit_of_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.isSplit_of_zpow

/-- info: 'TopComb.StageTangent.CircleBundle.isSplit_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.isSplit_of_trivial

/-- info: 'TopComb.StageTangent.CircleBundle.isSplit_eigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.isSplit_eigen

/-- info: 'TopComb.StageTangent.RealStructure.op_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.op_real_smul

/-- info: 'TopComb.StageTangent.RealStructure.continuous_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.continuous_op

/-- info: 'TopComb.StageTangent.RealStructure.op_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.op_diagonal

/-- info: 'TopComb.StageTangent.RealStructure.op_coordProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.op_coordProj

/-- info: 'TopComb.StageTangent.matVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.matVec_apply

/-- info: 'TopComb.StageTangent.matAdj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.matAdj_apply

/-- info: 'TopComb.StageTangent.matAdj_matVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.matAdj_matVec

/-- info: 'TopComb.StageTangent.inner_matVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.inner_matVec

/-- info: 'TopComb.StageTangent.inner_matAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.inner_matAdj

/-- info: 'TopComb.StageTangent.mem_fiber_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.mem_fiber_spread

/-- info: 'TopComb.StageTangent.continuous_weightCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.continuous_weightCoord

/-- info: 'TopComb.StageTangent.weightCoord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.weightCoord_ne_zero

/-- info: 'TopComb.StageTangent.weightCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.weightCoord_smul

/-- info: 'TopComb.StageTangent.norm_weightCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.norm_weightCoord

/-- info: 'TopComb.StageTangent.conj_weightCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.conj_weightCoord

/-- info: 'TopComb.StageTangent.weightNorm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.weightNorm_pos

/-- info: 'TopComb.StageTangent.weightNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.weightNorm_smul

/-- info: 'TopComb.StageTangent.weightNorm_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.weightNorm_neg

/-- info: 'TopComb.StageTangent.sum_stageCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.sum_stageCoord

/-- info: 'TopComb.StageTangent.matVec_stageCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.matVec_stageCoord_smul

/-- info: 'TopComb.StageTangent.CircleBundle.fiber_preStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.fiber_preStage

/-- info: 'TopComb.StageTangent.CircleBundle.mem_fiber_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.mem_fiber_stage

/-- info: 'TopComb.StageTangent.CircleBundle.matVec_stageCoord_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.matVec_stageCoord_injective

/-- info: 'TopComb.StageTangent.CircleBundle.hasRank_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.hasRank_stage

/-- info: 'TopComb.StageTangent.CircleBundle.stage_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.stage_pullback

/-- info: 'TopComb.StageTangent.CircleBundle.stageProjOp_matVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.stageProjOp_matVec

/-- info: 'TopComb.StageTangent.CircleBundle.IsSplit.isPart_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.IsSplit.isPart_stage

/-- info: 'TopComb.StageTangent.CircleBundle.stage_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.stage_part

/-- info: 'TopComb.StageTangent.CircleBundle.isSplit_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.isSplit_part

/-- info: 'TopComb.StageTangent.CircleBundle.fiber_part_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.fiber_part_part

/-- info: 'TopComb.StageTangent.CircleBundle.polyOf_stage_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.polyOf_stage_eq_prod

/-- info: 'TopComb.StageTangent.CircleBundle.mem_fiber_weightPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.mem_fiber_weightPart

/-- info: 'TopComb.StageTangent.CircleBundle.hasRank_weightPart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.hasRank_weightPart_zero

/-- info: 'TopComb.StageTangent.CircleBundle.stage_weightPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.stage_weightPart

/-- info: 'TopComb.StageTangent.CircleBundle.polyOf_stage_weightPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.polyOf_stage_weightPart

/-- info: 'TopComb.StageTangent.RealStructure.op_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.op_ne_zero

/-- info: 'TopComb.StageTangent.RealStructure.op_mem_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.op_mem_part

/-- info: 'TopComb.StageTangent.RealStructure.hasRank_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.hasRank_neg

/-- info: 'TopComb.StageTangent.RealStructure.polyOf_stage_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.polyOf_stage_neg

/-- info: 'TopComb.StageTangent.constantCoeff_half_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.constantCoeff_half_log

/-- info: 'TopComb.StageTangent.constantCoeff_sqrtSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.constantCoeff_sqrtSeries

/-- info: 'TopComb.StageTangent.constantCoeff_sqrtSeries_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.constantCoeff_sqrtSeries_ne_zero

/-- info: 'TopComb.StageTangent.sqrtSeries_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.sqrtSeries_mul_self

/-- info: 'TopComb.StageTangent.rescale_sqrtSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rescale_sqrtSeries

/-- info: 'TopComb.StageTangent.isUnit_constantCoeff_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.isUnit_constantCoeff_algebraMap

/-- info: 'TopComb.StageTangent.fieldClass_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.fieldClass_mul

/-- info: 'TopComb.StageTangent.fieldClass_mul_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.fieldClass_mul_series

/-- info: 'TopComb.StageTangent.map_fieldClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.map_fieldClass

/-- info: 'TopComb.StageTangent.coeff_fieldClass_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_fieldClass_mem

/-- info: 'TopComb.StageTangent.fieldClass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.fieldClass_one

/-- info: 'TopComb.StageTangent.fieldClass_C_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.fieldClass_C_mul

/-- info: 'TopComb.StageTangent.map_conjPoly_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.map_conjPoly_eq_prod

/-- info: 'TopComb.StageTangent.monic_conjPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.monic_conjPoly

/-- info: 'TopComb.StageTangent.fieldClass_conjPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.fieldClass_conjPoly

/-- info: 'TopComb.StageTangent.natDegree_conjPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.natDegree_conjPoly

/-- info: 'TopComb.StageTangent.halfClass_mul_conjPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.halfClass_mul_conjPoly

/-- info: 'TopComb.StageTangent.halfClass_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.halfClass_mul

/-- info: 'TopComb.StageTangent.map_halfClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.map_halfClass

/-- info: 'TopComb.StageTangent.coeff_halfClass_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_halfClass_mem

/-- info: 'TopComb.StageTangent.halfClass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.halfClass_one

/-- info: 'TopComb.StageTangent.rescale_expDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rescale_expDiff

/-- info: 'TopComb.StageTangent.rescale_localSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rescale_localSeries

/-- info: 'TopComb.StageTangent.rescale_localSeries_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rescale_localSeries_one

/-- info: 'TopComb.StageTangent.rescale_localSeries_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rescale_localSeries_of_sq

/-- info: 'TopComb.StageTangent.fieldClass_localSeries_conjPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.fieldClass_localSeries_conjPoly

/-- info: 'TopComb.StageTangent.exists_diagonalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.exists_diagonalization

/-- info: 'TopComb.StageTangent.eq_zero_of_add_I_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.eq_zero_of_add_I_smul

/-- info: 'TopComb.StageTangent.TangentModel.fiberMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.fiberMap_apply

/-- info: 'TopComb.StageTangent.TangentModel.map_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.map_mem

/-- info: 'TopComb.StageTangent.TangentModel.eq_zero_of_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.eq_zero_of_add

/-- info: 'TopComb.StageTangent.TangentModel.hasRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.hasRank

/-- info: 'TopComb.StageTangent.exists_tangentModel_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.exists_tangentModel_of_map

/-- info: 'TopComb.StageTangent.exists_tangentModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.exists_tangentModel

/-- info: 'TopComb.StageTangent.hasMFDerivAt_fiberIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.hasMFDerivAt_fiberIncl

/-- info: 'TopComb.StageTangent.verticalMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.verticalMap_apply

/-- info: 'TopComb.StageTangent.verticalDerivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.verticalDerivative_eq

/-- info: 'TopComb.StageTangent.continuous_verticalDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.continuous_verticalDerivative

/-- info: 'TopComb.StageTangent.verticalDerivative_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.verticalDerivative_smul

/-- info: 'TopComb.StageTangent.verticalMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.verticalMap_injective

/-- info: 'TopComb.StageTangent.exists_add_verticalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.exists_add_verticalMap

/-- info: 'TopComb.StageTangent.RealStructure.apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.apply_eq_zero

/-- info: 'TopComb.StageTangent.TangentModel.eq_zero_of_coordProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.eq_zero_of_coordProj

/-- info: 'TopComb.StageTangent.TangentModel.exists_coordProj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.exists_coordProj_eq

/-- info: 'TopComb.StageTangent.TangentModel.exists_weightModel_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.exists_weightModel_tube

/-- info: 'TopComb.StageTangent.exists_fixedPoint_tangentModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.exists_fixedPoint_tangentModels

/-- info: 'TopComb.StageTangent.rootOf_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rootOf_sq

/-- info: 'TopComb.StageTangent.toUnits_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.toUnits_injective

/-- info: 'TopComb.StageTangent.rootOf_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rootOf_one

/-- info: 'TopComb.StageTangent.rootOf_neg_one_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rootOf_neg_one_sq

/-- info: 'TopComb.StageTangent.rootOf_sq_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rootOf_sq_ne_one

/-- info: 'TopComb.StageTangent.rootOf_eq_one_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rootOf_eq_one_or

/-- info: 'TopComb.StageTangent.rootOf_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.rootOf_inv

/-- info: 'TopComb.StageTangent.coe_zpow_eq_signOf_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coe_zpow_eq_signOf_mul

/-- info: 'TopComb.StageTangent.signOf_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.signOf_mul_self

/-- info: 'TopComb.StageTangent.constantCoeff_localSeries_rootOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.constantCoeff_localSeries_rootOf

/-- info: 'TopComb.StageTangent.constantCoeff_localSeries_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.constantCoeff_localSeries_one

/-- info: 'TopComb.StageTangent.eq_one_or_neg_one_of_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.eq_one_or_neg_one_of_im

/-- info: 'TopComb.StageTangent.circle_one_ne_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.circle_one_ne_neg_one

/-- info: 'TopComb.StageTangent.coeff_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_mul_mem

/-- info: 'TopComb.StageTangent.coeff_one_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_one_mem

/-- info: 'TopComb.StageTangent.coeff_prod_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_prod_mem

/-- info: 'TopComb.StageTangent.fieldClass_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.fieldClass_prod

/-- info: 'TopComb.StageTangent.halfClass_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.halfClass_prod

/-- info: 'TopComb.StageTangent.monic_polyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.monic_polyOf

/-- info: 'TopComb.StageTangent.hasHomogeneousCoeff_polyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.hasHomogeneousCoeff_polyOf

/-- info: 'TopComb.StageTangent.polyOf_of_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polyOf_of_rank_zero

/-- info: 'TopComb.StageTangent.CircleBundle.hasRank_part_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.hasRank_part_zero

/-- info: 'TopComb.StageTangent.CircleBundle.monic_polyOf_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.monic_polyOf_stage

/-- info: 'TopComb.StageTangent.CircleBundle.hasHomogeneousCoeff_polyOf_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.hasHomogeneousCoeff_polyOf_stage

/-- info: 'TopComb.StageTangent.CircleBundle.polyOf_stage_of_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.polyOf_stage_of_rank_zero

/-- info: 'TopComb.StageTangent.CircleBundle.coeff_localClass_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.coeff_localClass_mem

/-- info: 'TopComb.StageTangent.CircleBundle.localClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.localClass_eq

/-- info: 'TopComb.StageTangent.CircleBundle.polyOf_stage_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.polyOf_stage_pullback

/-- info: 'TopComb.StageTangent.CircleBundle.map_localClass_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.map_localClass_pullback

/-- info: 'TopComb.StageTangent.CircleBundle.part_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.part_part

/-- info: 'TopComb.StageTangent.CircleBundle.existsUnique_signedWeight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.existsUnique_signedWeight

/-- info: 'TopComb.StageTangent.CircleBundle.eigenPoly_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.eigenPoly_of_trivial

/-- info: 'TopComb.StageTangent.RealStructure.weightPoly_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.weightPoly_neg

/-- info: 'TopComb.StageTangent.RealStructure.localClass_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.localClass_of_trivial

/-- info: 'TopComb.StageTangent.mem_polynomialDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.mem_polynomialDegree

/-- info: 'TopComb.StageTangent.monomial_mem_polynomialDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.monomial_mem_polynomialDegree

/-- info: 'TopComb.StageTangent.C_mem_polynomialDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.C_mem_polynomialDegree

/-- info: 'TopComb.StageTangent.X_mem_polynomialDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.X_mem_polynomialDegree

/-- info: 'TopComb.StageTangent.constDecompose_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.constDecompose_of_mem

/-- info: 'TopComb.StageTangent.polynomialDecompose_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polynomialDecompose_monomial

/-- info: 'TopComb.StageTangent.coeff_tangentSeries_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_tangentSeries_mem

/-- info: 'TopComb.StageTangent.exists_gradedHom_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.exists_gradedHom_eq

/-- info: 'TopComb.StageTangent.hasHomogeneousCoeff_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.hasHomogeneousCoeff_comp

/-- info: 'TopComb.StageTangent.CircleBundle.map_halfClass_evenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.map_halfClass_evenMap

/-- info: 'TopComb.StageTangent.CircleBundle.monic_liftedPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.monic_liftedPoly

/-- info: 'TopComb.StageTangent.CircleBundle.coeff_liftedClass_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.coeff_liftedClass_mem

/-- info: 'TopComb.StageTangent.CircleBundle.map_liftedClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.map_liftedClass

/-- info: 'TopComb.StageTangent.CircleBundle.map_liftedClass_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.map_liftedClass_two

/-- info: 'TopComb.StageTangent.CircleBundle.map_liftedClass_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.map_liftedClass_unit

/-- info: 'TopComb.StageTangent.CircleBundle.localClass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.localClass_one

/-- info: 'TopComb.StageTangent.CircleBundle.map_fiberIncl_localClass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.CircleBundle.map_fiberIncl_localClass_one

/-- info: 'TopComb.StageTangent.RealStructure.map_localClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.RealStructure.map_localClass

/-- info: 'TopComb.StageTangent.bernoulli_two_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.bernoulli_two_mul_ne_zero

/-- info: 'TopComb.StageTangent.coeff_logOf_aHatSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_logOf_aHatSeries

/-- info: 'TopComb.StageTangent.coeff_subst_exp_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_subst_exp_of_order

/-- info: 'TopComb.StageTangent.coeff_halfClass_localSeries_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.coeff_halfClass_localSeries_one

/-- info: 'TopComb.StageTangent.bernoulli_coefficient_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.bernoulli_coefficient_ne_zero

/-- info: 'TopComb.StageTangent.powerSum_X_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.powerSum_X_pow

/-- info: 'TopComb.StageTangent.exists_inverse_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.exists_inverse_framing

/-- info: 'TopComb.StageTangent.hasRank_trivial_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.hasRank_trivial_fin

/-- info: 'TopComb.StageTangent.polyOf_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polyOf_complexify

/-- info: 'TopComb.StageTangent.polyOf_of_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.polyOf_of_framing

/-- info: 'TopComb.StageTangent.injective_cohomologyMap_compl_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.injective_cohomologyMap_compl_point

/-- info: 'TopComb.StageTangent.TangentModel.powerSum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.powerSum_eq_zero

/-- info: 'TopComb.StageTangent.TangentModel.powerSum_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.powerSum_complexify

/-- info: 'TopComb.StageTangent.TangentModel.coeff_tangentSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageTangent.TangentModel.coeff_tangentSeries
