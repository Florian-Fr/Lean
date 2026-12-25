module

import TopComb.GenusLocalization.Homogenization
import TopComb.GenusLocalization.StageThom
import TopComb.GenusLocalization.PathFrames
import TopComb.GenusLocalization.LoopOrientations
import TopComb.GenusLocalization.NormalBlocks
import TopComb.GenusLocalization.NormalFrames
import TopComb.GenusLocalization.SupportTransport
import TopComb.GenusLocalization.FixedFrames
import TopComb.GenusLocalization.FrameMatching
import TopComb.GenusLocalization.RestrictedTubes
import TopComb.GenusLocalization.RestrictedModels
import TopComb.GenusLocalization.FibreSigns
import TopComb.GenusLocalization.FrameClasses
import TopComb.GenusLocalization.FibreComparison
import TopComb.GenusLocalization.NormalClasses
import TopComb.GenusLocalization.NormalSigns
import TopComb.GenusLocalization.NormalEuler
import TopComb.GenusLocalization.FixedIntegrals
import TopComb.GenusLocalization.LocalContributions
import TopComb.GenusLocalization.ComponentSums
import TopComb.GenusLocalization.PowerSumVanishing

/-! # Axiom audit of the library: localization of the genus of a circle action

Checks that the results of `TopComb/GenusLocalization/` on the contributions of the fixed point
components of a circle action, on their signs and on the vanishing of the top power sum of an almost
parallelizable manifold depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/GenusLocalization.lean`. -/

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.natDegree_le

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.sub

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.sum

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.mul

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.one

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.prod

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.C_mul_X_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.C_mul_X_pow

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.eq_zero_of_eval_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.eq_zero_of_eval_two

/-- info: 'TopComb.GenusLocalization.IsHomogeneousPoly.eq_of_eval_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsHomogeneousPoly.eq_of_eval_two_eq

/-- info: 'TopComb.GenusLocalization.algebraMap_half_mul_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.algebraMap_half_mul_two

/-- info: 'TopComb.GenusLocalization.exists_homogenization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_homogenization

/-- info: 'TopComb.GenusLocalization.exists_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_quotient

/-- info: 'TopComb.GenusLocalization.relOrbit_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.relOrbit_eq_zero

/-- info: 'TopComb.GenusLocalization.bijective_relProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.bijective_relProj

/-- info: 'TopComb.GenusLocalization.rel_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.rel_comp_eq

/-- info: 'TopComb.GenusLocalization.rel_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.rel_eq_self

/-- info: 'TopComb.GenusLocalization.bijective_rel_of_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.bijective_rel_of_inverse

/-- info: 'TopComb.GenusLocalization.rel_eq_of_homotopy_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.rel_eq_of_homotopy_pairs

/-- info: 'TopComb.GenusLocalization.mapsTo_sliceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.mapsTo_sliceMap

/-- info: 'TopComb.GenusLocalization.mapsTo_prodTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.mapsTo_prodTotal

/-- info: 'TopComb.GenusLocalization.prodTotalInv_prodTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.prodTotalInv_prodTotal

/-- info: 'TopComb.GenusLocalization.bijective_rel_prodTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.bijective_rel_prodTotal

/-- info: 'TopComb.GenusLocalization.rel_prod_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.rel_prod_eq_zero

/-- info: 'TopComb.GenusLocalization.bijective_rel_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.bijective_rel_slice

/-- info: 'TopComb.GenusLocalization.bijective_supportPull_fiberIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.bijective_supportPull_fiberIncl

/-- info: 'TopComb.GenusLocalization.exists_path_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_path_coordinates

/-- info: 'TopComb.GenusLocalization.continuous_symm_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.continuous_symm_of_continuous

/-- info: 'TopComb.GenusLocalization.exists_complement_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_complement_frame

/-- info: 'TopComb.GenusLocalization.locallyPathConnectedSpace_of_isLocalHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.locallyPathConnectedSpace_of_isLocalHomeomorph

/-- info: 'TopComb.GenusLocalization.mk_orientation_eq_of_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.mk_orientation_eq_of_det_pos

/-- info: 'TopComb.GenusLocalization.nonempty_orientation_of_loops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.nonempty_orientation_of_loops

/-- info: 'TopComb.GenusLocalization.normalProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.normalProj_apply

/-- info: 'TopComb.GenusLocalization.normalIncl_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.normalIncl_fst

/-- info: 'TopComb.GenusLocalization.normalProj_normalIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.normalProj_normalIncl

/-- info: 'TopComb.GenusLocalization.diagMap_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.diagMap_eq_self_iff

/-- info: 'TopComb.GenusLocalization.re_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.re_eq_one_iff

/-- info: 'TopComb.GenusLocalization.det_pos_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.det_pos_of_path

/-- info: 'TopComb.GenusLocalization.exists_normal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_normal_block

/-- info: 'TopComb.GenusLocalization.even_sum_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.even_sum_of_forall_ne

/-- info: 'TopComb.GenusLocalization.exists_normal_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_normal_frame

/-- info: 'TopComb.GenusLocalization.supportPull_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.supportPull_eq_of_homotopy

/-- info: 'TopComb.GenusLocalization.fiberMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.fiberMap_mem

/-- info: 'TopComb.GenusLocalization.eq_zero_of_forall_supportPull_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.eq_zero_of_forall_supportPull_fiber

/-- info: 'TopComb.GenusLocalization.eq_zero_of_supportPull_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.eq_zero_of_supportPull_fiber

/-- info: 'TopComb.GenusLocalization.conjOn_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.conjOn_of_mem

/-- info: 'TopComb.GenusLocalization.conjOn_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.conjOn_of_notMem

/-- info: 'TopComb.GenusLocalization.conjOn_conjOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.conjOn_conjOn

/-- info: 'TopComb.GenusLocalization.signWeight_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.signWeight_zero

/-- info: 'TopComb.GenusLocalization.conjOn_signWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.conjOn_signWeight

/-- info: 'TopComb.GenusLocalization.exists_tangent_of_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_tangent_of_op

/-- info: 'TopComb.GenusLocalization.weightOp_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.weightOp_of_mem

/-- info: 'TopComb.GenusLocalization.isSplit_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.isSplit_point

/-- info: 'TopComb.GenusLocalization.exists_isTangentFrame_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_isTangentFrame_of_family

/-- info: 'TopComb.GenusLocalization.exists_isTangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_isTangentFrame

/-- info: 'TopComb.GenusLocalization.quadMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.quadMap_apply

/-- info: 'TopComb.GenusLocalization.quadMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.quadMap_fst

/-- info: 'TopComb.GenusLocalization.mem_ker_quadMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.mem_ker_quadMap

/-- info: 'TopComb.GenusLocalization.finrank_ker_quadMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.finrank_ker_quadMap

/-- info: 'TopComb.GenusLocalization.exists_perm_of_intertwine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_perm_of_intertwine

/-- info: 'TopComb.GenusLocalization.IsTangentFrame.permute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsTangentFrame.permute

/-- info: 'TopComb.GenusLocalization.im_signWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.im_signWeight_nonneg

/-- info: 'TopComb.GenusLocalization.IsTangentFrame.exists_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsTangentFrame.exists_perm

/-- info: 'TopComb.GenusLocalization.signOf_eq_signWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.signOf_eq_signWeight

/-- info: 'TopComb.GenusLocalization.prod_signOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.prod_signOf_eq

/-- info: 'TopComb.GenusLocalization.RestrictedTotal.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.RestrictedTotal.ext

/-- info: 'TopComb.GenusLocalization.RestrictedTotal.continuous_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.RestrictedTotal.continuous_iff

/-- info: 'TopComb.GenusLocalization.RestrictedTotal.lift_toPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.RestrictedTotal.lift_toPullback

/-- info: 'TopComb.GenusLocalization.RestrictedTotal.mem_range_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.RestrictedTotal.mem_range_zero

/-- info: 'TopComb.GenusLocalization.apply_eq_zero_of_natAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.apply_eq_zero_of_natAbs

/-- info: 'TopComb.GenusLocalization.exists_weightModel_restricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_weightModel_restricted

/-- info: 'TopComb.GenusLocalization.conjCoord_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.conjCoord_apply

/-- info: 'TopComb.GenusLocalization.conjCoord_conjCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.conjCoord_conjCoord

/-- info: 'TopComb.GenusLocalization.conjSign_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.conjSign_mul_self

/-- info: 'TopComb.GenusLocalization.det_conjCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.det_conjCoord

/-- info: 'TopComb.GenusLocalization.supportMap_eq_complZeroPairIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.supportMap_eq_complZeroPairIso

/-- info: 'TopComb.GenusLocalization.bijective_smul_fibreThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.bijective_smul_fibreThom

/-- info: 'TopComb.GenusLocalization.bijective_smul_fibreClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.bijective_smul_fibreClass

/-- info: 'TopComb.GenusLocalization.fibreClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.fibreClass_eq

/-- info: 'TopComb.GenusLocalization.fibreThom_eq_supportPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.fibreThom_eq_supportPull

/-- info: 'TopComb.GenusLocalization.IsTangentFrame.coordProj_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.IsTangentFrame.coordProj_eq_sum

/-- info: 'TopComb.GenusLocalization.tangentAt_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.tangentAt_tubeMap

/-- info: 'TopComb.GenusLocalization.stageVector_mem_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.stageVector_mem_support

/-- info: 'TopComb.GenusLocalization.exists_frame_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_frame_coordinates

/-- info: 'TopComb.GenusLocalization.exists_supportPull_thom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_supportPull_thom

/-- info: 'TopComb.GenusLocalization.exists_frame_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_frame_path

/-- info: 'TopComb.GenusLocalization.continuous_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.continuous_tubeMap

/-- info: 'TopComb.GenusLocalization.eq_zero_of_dAct_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.eq_zero_of_dAct_tubeMap

/-- info: 'TopComb.GenusLocalization.exists_fibre_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_fibre_comparison

/-- info: 'TopComb.GenusLocalization.nonempty_normalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.nonempty_normalOrientation

/-- info: 'TopComb.GenusLocalization.mem_support_stageTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.mem_support_stageTotal

/-- info: 'TopComb.GenusLocalization.euler_restrictClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.euler_restrictClass

/-- info: 'TopComb.GenusLocalization.fiberIncl_mem_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.fiberIncl_mem_support

/-- info: 'TopComb.GenusLocalization.supportPull_restrictClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.supportPull_restrictClass

/-- info: 'TopComb.GenusLocalization.eq_zero_of_supportPull_stageVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.eq_zero_of_supportPull_stageVector

/-- info: 'TopComb.GenusLocalization.prod_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.prod_coordinates

/-- info: 'TopComb.GenusLocalization.signOf_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.signOf_zero

/-- info: 'TopComb.GenusLocalization.zpow_signWeight_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.zpow_signWeight_eq_one

/-- info: 'TopComb.GenusLocalization.normalSign_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.normalSign_mul_self

/-- info: 'TopComb.GenusLocalization.conjSign_mul_prod_signOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.conjSign_mul_prod_signOf

/-- info: 'TopComb.GenusLocalization.finrank_normalCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.finrank_normalCoord

/-- info: 'TopComb.GenusLocalization.NormalPart.hasRank_normalStageBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.hasRank_normalStageBundle

/-- info: 'TopComb.GenusLocalization.NormalPart.finrank_weightFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.finrank_weightFiber

/-- info: 'TopComb.GenusLocalization.NormalPart.evenClass_euler_thom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.evenClass_euler_thom

/-- info: 'TopComb.GenusLocalization.NormalPart.exists_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.exists_frame

/-- info: 'TopComb.GenusLocalization.NormalPart.mul_normalSign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.mul_normalSign_eq

/-- info: 'TopComb.GenusLocalization.surjective_forget_of_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.surjective_forget_of_eq_univ

/-- info: 'TopComb.GenusLocalization.eval₂_chernPoly_of_rank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.eval₂_chernPoly_of_rank_eq_zero

/-- info: 'TopComb.GenusLocalization.exists_supportPull_fiber_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_supportPull_fiber_eq

/-- info: 'TopComb.GenusLocalization.NormalPart.finrank_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.finrank_model

/-- info: 'TopComb.GenusLocalization.NormalPart.normalSign_eq_of_rank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.normalSign_eq_of_rank_eq_zero

/-- info: 'TopComb.GenusLocalization.NormalPart.exists_restrictClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.exists_restrictClass_eq

/-- info: 'TopComb.GenusLocalization.NormalPart.evenClass_euler_thom'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.NormalPart.evenClass_euler_thom'

/-- info: 'TopComb.GenusLocalization.exists_normalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_normalClass

/-- info: 'TopComb.GenusLocalization.eq_zero_of_finrank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.eq_zero_of_finrank_lt

/-- info: 'TopComb.GenusLocalization.mem_support_of_splitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.mem_support_of_splitMap

/-- info: 'TopComb.GenusLocalization.fiberThom_thom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.fiberThom_thom

/-- info: 'TopComb.GenusLocalization.integralForm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.integralForm_eq_zero

/-- info: 'TopComb.GenusLocalization.integralForm_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.integralForm_proj

/-- info: 'TopComb.GenusLocalization.integral_thom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.integral_thom

/-- info: 'TopComb.GenusLocalization.rootOf_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.rootOf_eq_one_iff

/-- info: 'TopComb.GenusLocalization.isHomogeneousPoly_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.isHomogeneousPoly_iff

/-- info: 'TopComb.GenusLocalization.stageEval_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.stageEval_mem

/-- info: 'TopComb.GenusLocalization.evenMap_fiberIncl_stageEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.evenMap_fiberIncl_stageEval

/-- info: 'TopComb.GenusLocalization.eval_two_liftedEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.eval_two_liftedEuler

/-- info: 'TopComb.GenusLocalization.nontrivial_evenCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.nontrivial_evenCohomology

/-- info: 'TopComb.GenusLocalization.natDegree_polyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.natDegree_polyOf

/-- info: 'TopComb.GenusLocalization.isHomogeneousPoly_liftedEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.isHomogeneousPoly_liftedEuler

/-- info: 'TopComb.GenusLocalization.stageEval_liftedEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.stageEval_liftedEuler

/-- info: 'TopComb.GenusLocalization.lowerNilpotent_polyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.lowerNilpotent_polyOf

/-- info: 'TopComb.GenusLocalization.localDim_fixedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.localDim_fixedComponent

/-- info: 'TopComb.GenusLocalization.isLocalFactor_fixedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.isLocalFactor_fixedComponent

/-- info: 'TopComb.GenusLocalization.isHomogeneousPoly_fixedLiftedEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.isHomogeneousPoly_fixedLiftedEuler

/-- info: 'TopComb.GenusLocalization.stageEval_fixedLiftedEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.stageEval_fixedLiftedEuler

/-- info: 'TopComb.GenusLocalization.fixedStageEuler_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.fixedStageEuler_mem

/-- info: 'TopComb.GenusLocalization.exists_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_integral_eq

/-- info: 'TopComb.GenusLocalization.exists_localCoeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_localCoeff_eq

/-- info: 'TopComb.GenusLocalization.localCoeff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.localCoeff_eq_zero

/-- info: 'TopComb.GenusLocalization.normalSign_mul_neg_one_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.normalSign_mul_neg_one_pow

/-- info: 'TopComb.GenusLocalization.exists_evenClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_evenClass_eq

/-- info: 'TopComb.GenusLocalization.fixedStageEuler_mul_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.fixedStageEuler_mul_prod

/-- info: 'TopComb.GenusLocalization.fixedPartRank_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.fixedPartRank_add

/-- info: 'TopComb.GenusLocalization.map_localClass_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.map_localClass_restrict

/-- info: 'TopComb.GenusLocalization.sum_localCoeff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.sum_localCoeff_eq_zero

/-- info: 'TopComb.GenusLocalization.subset_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.subset_of_isPreconnected

/-- info: 'TopComb.GenusLocalization.stageMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.stageMap_congr

/-- info: 'TopComb.GenusLocalization.exists_toUnits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_toUnits_eq

/-- info: 'TopComb.GenusLocalization.sum_localCoeff_fixedPoints_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.sum_localCoeff_fixedPoints_eq_zero

/-- info: 'TopComb.GenusLocalization.exists_rank_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.exists_rank_ne_zero

/-- info: 'TopComb.GenusLocalization.powerSum_tangentModel_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenusLocalization.powerSum_tangentModel_eq_zero
