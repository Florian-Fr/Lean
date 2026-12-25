module

import TopComb.Index.TangentRotation.TwoPointFibre
import TopComb.Index.TangentRotation.Action
import TopComb.Index.TangentRotation.Map

/-! # The rotations of the tangent planes of the two-sphere -/

-- TopComb.Index.TangentRotation.TwoPointFibre

#check TopComb.TangentRotation.localIndex_trans_self
/-- info: 'TopComb.TangentRotation.localIndex_trans_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.localIndex_trans_self

#check TopComb.TangentRotation.localIndex_apply_apply
/-- info: 'TopComb.TangentRotation.localIndex_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.localIndex_apply_apply

#check TopComb.TangentRotation.degree_eq_two_or_eq_neg_two
/-- info: 'TopComb.TangentRotation.degree_eq_two_or_eq_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.degree_eq_two_or_eq_neg_two

-- TopComb.Index.TangentRotation.Action

#check TopComb.TangentRotation.Source
/-- info: 'TopComb.TangentRotation.Source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.Source

#check TopComb.TangentRotation.Model
/-- info: 'TopComb.TangentRotation.Model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.Model

#check TopComb.TangentRotation.finrank_model
/-- info: 'TopComb.TangentRotation.finrank_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.finrank_model

#check TopComb.TangentRotation.axial
/-- info: 'TopComb.TangentRotation.axial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.axial

#check TopComb.TangentRotation.tang
/-- info: 'TopComb.TangentRotation.tang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.tang

#check TopComb.TangentRotation.turn
/-- info: 'TopComb.TangentRotation.turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.turn

#check TopComb.TangentRotation.rot
/-- info: 'TopComb.TangentRotation.rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.rot

#check TopComb.TangentRotation.sum_sq_eq_one
/-- info: 'TopComb.TangentRotation.sum_sq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.sum_sq_eq_one

#check TopComb.TangentRotation.mem_sphere_of_sum_sq
/-- info: 'TopComb.TangentRotation.mem_sphere_of_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.mem_sphere_of_sum_sq

#check TopComb.TangentRotation.axis_sq
/-- info: 'TopComb.TangentRotation.axis_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.axis_sq

#check TopComb.TangentRotation.point_sq
/-- info: 'TopComb.TangentRotation.point_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.point_sq

#check TopComb.TangentRotation.circle_sq
/-- info: 'TopComb.TangentRotation.circle_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.circle_sq

#check TopComb.TangentRotation.rot_zero
/-- info: 'TopComb.TangentRotation.rot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.rot_zero

#check TopComb.TangentRotation.rot_mem
/-- info: 'TopComb.TangentRotation.rot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.rot_mem

#check TopComb.TangentRotation.rot_one
/-- info: 'TopComb.TangentRotation.rot_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.rot_one

#check TopComb.TangentRotation.rot_mul
/-- info: 'TopComb.TangentRotation.rot_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.rot_mul

#check TopComb.TangentRotation.smul_fst
/-- info: 'TopComb.TangentRotation.smul_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.smul_fst

#check TopComb.TangentRotation.coe_smul_snd
/-- info: 'TopComb.TangentRotation.coe_smul_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coe_smul_snd

#check TopComb.TangentRotation.contDiff_rot
/-- info: 'TopComb.TangentRotation.contDiff_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.contDiff_rot

#check TopComb.TangentRotation.contMDiff_axis
/-- info: 'TopComb.TangentRotation.contMDiff_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.contMDiff_axis

#check TopComb.TangentRotation.contMDiff_point
/-- info: 'TopComb.TangentRotation.contMDiff_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.contMDiff_point

#check TopComb.TangentRotation.continuous_axis
/-- info: 'TopComb.TangentRotation.continuous_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.continuous_axis

#check TopComb.TangentRotation.continuous_point
/-- info: 'TopComb.TangentRotation.continuous_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.continuous_point

#check TopComb.TangentRotation.contMDiff_mk
/-- info: 'TopComb.TangentRotation.contMDiff_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.contMDiff_mk

#check TopComb.TangentRotation.contMDiffSMul_source
/-- info: 'TopComb.TangentRotation.contMDiffSMul_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.contMDiffSMul_source

#check TopComb.TangentRotation.isLocallySmooth_source
/-- info: 'TopComb.TangentRotation.isLocallySmooth_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.isLocallySmooth_source

#check TopComb.TangentRotation.tangential
/-- info: 'TopComb.TangentRotation.tangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.tangential

#check TopComb.TangentRotation.tangential_smul
/-- info: 'TopComb.TangentRotation.tangential_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.tangential_smul

#check TopComb.TangentRotation.axial_rot
/-- info: 'TopComb.TangentRotation.axial_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.axial_rot

#check TopComb.TangentRotation.tangential_isotropic
/-- info: 'TopComb.TangentRotation.tangential_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.tangential_isotropic

#check TopComb.TangentRotation.sum_tang_sq
/-- info: 'TopComb.TangentRotation.sum_tang_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.sum_tang_sq

#check TopComb.TangentRotation.cross_tang_turn
/-- info: 'TopComb.TangentRotation.cross_tang_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.cross_tang_turn

#check TopComb.TangentRotation.apply_succ_eq
/-- info: 'TopComb.TangentRotation.apply_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.apply_succ_eq

#check TopComb.TangentRotation.turn_eq_zero
/-- info: 'TopComb.TangentRotation.turn_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.turn_eq_zero

#check TopComb.TangentRotation.rot_eq_self
/-- info: 'TopComb.TangentRotation.rot_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.rot_eq_self

#check TopComb.TangentRotation.smul_eq_self_iff
/-- info: 'TopComb.TangentRotation.smul_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.smul_eq_self_iff

#check TopComb.TangentRotation.exists_ne_one
/-- info: 'TopComb.TangentRotation.exists_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.exists_ne_one

#check TopComb.TangentRotation.mem_fixed_top_iff
/-- info: 'TopComb.TangentRotation.mem_fixed_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.mem_fixed_top_iff

#check TopComb.TangentRotation.stabilizer_eq
/-- info: 'TopComb.TangentRotation.stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.stabilizer_eq

#check TopComb.TangentRotation.fixedHomeomorph
/-- info: 'TopComb.TangentRotation.fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.fixedHomeomorph

#check TopComb.TangentRotation.connectedSpace_fixed
/-- info: 'TopComb.TangentRotation.connectedSpace_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.connectedSpace_fixed

#check TopComb.TangentRotation.coveringDim_fixed
/-- info: 'TopComb.TangentRotation.coveringDim_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coveringDim_fixed

-- TopComb.Index.TangentRotation.Map

#check TopComb.TangentRotation.targetRep
/-- info: 'TopComb.TangentRotation.targetRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.targetRep

#check TopComb.TangentRotation.Target
/-- info: 'TopComb.TangentRotation.Target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.Target

#check TopComb.TangentRotation.coord
/-- info: 'TopComb.TangentRotation.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coord

#check TopComb.TangentRotation.source_sq
/-- info: 'TopComb.TangentRotation.source_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.source_sq

#check TopComb.TangentRotation.tang_sq_eq_turn_sq
/-- info: 'TopComb.TangentRotation.tang_sq_eq_turn_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.tang_sq_eq_turn_sq

#check TopComb.TangentRotation.coord_ne_zero
/-- info: 'TopComb.TangentRotation.coord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coord_ne_zero

#check TopComb.TangentRotation.continuous_axis_apply
/-- info: 'TopComb.TangentRotation.continuous_axis_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.continuous_axis_apply

#check TopComb.TangentRotation.continuous_point_apply
/-- info: 'TopComb.TangentRotation.continuous_point_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.continuous_point_apply

#check TopComb.TangentRotation.continuous_coord
/-- info: 'TopComb.TangentRotation.continuous_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.continuous_coord

#check TopComb.TangentRotation.blowDown
/-- info: 'TopComb.TangentRotation.blowDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.blowDown

#check TopComb.TangentRotation.coe_blowDown
/-- info: 'TopComb.TangentRotation.coe_blowDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coe_blowDown

#check TopComb.TangentRotation.blowDown_eq_of_coord
/-- info: 'TopComb.TangentRotation.blowDown_eq_of_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.blowDown_eq_of_coord

#check TopComb.TangentRotation.coord_smul
/-- info: 'TopComb.TangentRotation.coord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coord_smul

#check TopComb.TangentRotation.blowDown_smul
/-- info: 'TopComb.TangentRotation.blowDown_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.blowDown_smul

#check TopComb.TangentRotation.exists_coord_eq
/-- info: 'TopComb.TangentRotation.exists_coord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.exists_coord_eq

#check TopComb.TangentRotation.upper
/-- info: 'TopComb.TangentRotation.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.upper

#check TopComb.TangentRotation.isOpen_upper
/-- info: 'TopComb.TangentRotation.isOpen_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.isOpen_upper

#check TopComb.TangentRotation.eq_of_tangential_eq
/-- info: 'TopComb.TangentRotation.eq_of_tangential_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.eq_of_tangential_eq

#check TopComb.TangentRotation.injOn_blowDown
/-- info: 'TopComb.TangentRotation.injOn_blowDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.injOn_blowDown

#check TopComb.TangentRotation.continuous_of_apply
/-- info: 'TopComb.TangentRotation.continuous_of_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.continuous_of_apply

#check TopComb.TangentRotation.quarterTurn
/-- info: 'TopComb.TangentRotation.quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.quarterTurn

#check TopComb.TangentRotation.firstRep
/-- info: 'TopComb.TangentRotation.firstRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.firstRep

#check TopComb.TangentRotation.sphereHomeomorph
/-- info: 'TopComb.TangentRotation.sphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.sphereHomeomorph

#check TopComb.TangentRotation.basePoint
/-- info: 'TopComb.TangentRotation.basePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.basePoint

#check TopComb.TangentRotation.coord_quarterTurn
/-- info: 'TopComb.TangentRotation.coord_quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coord_quarterTurn

#check TopComb.TangentRotation.basePoint_mem_upper
/-- info: 'TopComb.TangentRotation.basePoint_mem_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.basePoint_mem_upper

#check TopComb.TangentRotation.quarterTurn_basePoint_ne
/-- info: 'TopComb.TangentRotation.quarterTurn_basePoint_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.quarterTurn_basePoint_ne

#check TopComb.TangentRotation.coord_basePoint
/-- info: 'TopComb.TangentRotation.coord_basePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coord_basePoint

#check TopComb.TangentRotation.fibre_basePoint
/-- info: 'TopComb.TangentRotation.fibre_basePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.fibre_basePoint

#check TopComb.TangentRotation.degree_blowDown
/-- info: 'TopComb.TangentRotation.degree_blowDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.degree_blowDown

#check TopComb.TangentRotation.targetAction
/-- info: 'TopComb.TangentRotation.targetAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.targetAction

#check TopComb.TangentRotation.isEquiv_blowDown
/-- info: 'TopComb.TangentRotation.isEquiv_blowDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.isEquiv_blowDown

#check TopComb.TangentRotation.finrank_fixedVec_bot
/-- info: 'TopComb.TangentRotation.finrank_fixedVec_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.finrank_fixedVec_bot

#check TopComb.TangentRotation.deg_blowDown
/-- info: 'TopComb.TangentRotation.deg_blowDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.deg_blowDown

#check TopComb.TangentRotation.nonempty_fixedRow
/-- info: 'TopComb.TangentRotation.nonempty_fixedRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.nonempty_fixedRow

#check TopComb.TangentRotation.deg_blowDown_manifold
/-- info: 'TopComb.TangentRotation.deg_blowDown_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.deg_blowDown_manifold

#check TopComb.TangentRotation.nonempty_degreeRow
/-- info: 'TopComb.TangentRotation.nonempty_degreeRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.nonempty_degreeRow

#check TopComb.TangentRotation.coveringDim_fixed_target
/-- info: 'TopComb.TangentRotation.coveringDim_fixed_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentRotation.coveringDim_fixed_target
