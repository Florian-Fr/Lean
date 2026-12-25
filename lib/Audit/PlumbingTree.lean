module

import TopComb.TransformationGroups.PlumbingTree.Charts
import TopComb.TransformationGroups.PlumbingTree.Basic
import TopComb.TransformationGroups.PlumbingTree.Bordered
import TopComb.TransformationGroups.PlumbingTree.Manifold
import TopComb.TransformationGroups.PlumbingTree.Fixed
import TopComb.TransformationGroups.PlumbingTree.TreeInduction
import TopComb.TransformationGroups.PlumbingTree.BoundaryConnected
import TopComb.TransformationGroups.PlumbingTree.SimplyConnected
import TopComb.TransformationGroups.PlumbingTree.PairClasses
import TopComb.TransformationGroups.PlumbingTree.BundleClasses
import TopComb.TransformationGroups.PlumbingTree.ClassesOfPairs
import TopComb.TransformationGroups.PlumbingTree.IntersectionMatrix
import TopComb.TransformationGroups.PlumbingTree.EulerNumber
import TopComb.TransformationGroups.PlumbingTree.BoundaryClasses
import TopComb.TransformationGroups.PlumbingTree.EEight

/-!
# Axiom audit: equivariant plumbing according to a tree

The results for Section V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(pp. 266–272), on the plumbing of tangent disk bundles according to a tree: each `#print axioms` is
guarded to list only Lean's three standard axioms.
-/

#check TopComb.TangentDisk.one_add_norm_sq_pos
/-- info: 'TopComb.TangentDisk.one_add_norm_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.one_add_norm_sq_pos

#check TopComb.TangentDisk.one_add_stereoHeight
/-- info: 'TopComb.TangentDisk.one_add_stereoHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.one_add_stereoHeight

#check TopComb.TangentDisk.one_add_stereoHeight_pos
/-- info: 'TopComb.TangentDisk.one_add_stereoHeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.one_add_stereoHeight_pos

#check TopComb.TangentDisk.stereoHeight_sq
/-- info: 'TopComb.TangentDisk.stereoHeight_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.stereoHeight_sq

#check TopComb.TangentDisk.continuous_stereoHeight
/-- info: 'TopComb.TangentDisk.continuous_stereoHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_stereoHeight

#check TopComb.TangentDisk.height_poleChart
/-- info: 'TopComb.TangentDisk.height_poleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.height_poleChart

#check TopComb.TangentDisk.base_poleChart
/-- info: 'TopComb.TangentDisk.base_poleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.base_poleChart

#check TopComb.TangentDisk.coord_poleChart
/-- info: 'TopComb.TangentDisk.coord_poleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.coord_poleChart

#check TopComb.TangentDisk.height_poleChart_ne
/-- info: 'TopComb.TangentDisk.height_poleChart_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.height_poleChart_ne

#check TopComb.TangentDisk.stereo_poleChart
/-- info: 'TopComb.TangentDisk.stereo_poleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.stereo_poleChart

#check TopComb.TangentDisk.poleChart_injective
/-- info: 'TopComb.TangentDisk.poleChart_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.poleChart_injective

#check TopComb.TangentDisk.isUnit_poleChart_iff
/-- info: 'TopComb.TangentDisk.isUnit_poleChart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isUnit_poleChart_iff

#check TopComb.TangentDisk.continuous_poleChart
/-- info: 'TopComb.TangentDisk.continuous_poleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_poleChart

#check TopComb.TangentDisk.norm_coord_le
/-- info: 'TopComb.TangentDisk.norm_coord_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.norm_coord_le

#check TopComb.TangentDisk.norm_stereo_sq
/-- info: 'TopComb.TangentDisk.norm_stereo_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.norm_stereo_sq

#check TopComb.TangentDisk.poleChart_stereo_coord
/-- info: 'TopComb.TangentDisk.poleChart_stereo_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.poleChart_stereo_coord

#check TopComb.TangentDisk.range_poleChart
/-- info: 'TopComb.TangentDisk.range_poleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.range_poleChart

#check TopComb.TangentDisk.continuousOn_stereo
/-- info: 'TopComb.TangentDisk.continuousOn_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuousOn_stereo

#check TopComb.TangentDisk.isOpen_height_ne
/-- info: 'TopComb.TangentDisk.isOpen_height_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isOpen_height_ne

#check TopComb.TangentDisk.isOpenEmbedding_poleChart
/-- info: 'TopComb.TangentDisk.isOpenEmbedding_poleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isOpenEmbedding_poleChart

#check TopComb.TangentDisk.poleChart_smul
/-- info: 'TopComb.TangentDisk.poleChart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.poleChart_smul

#check TopComb.inner_sphereBasePoint
/-- info: 'TopComb.inner_sphereBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sphereBasePoint

#check TopComb.inner_sphereBasePoint'
/-- info: 'TopComb.inner_sphereBasePoint'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sphereBasePoint'

#check TopComb.sphereBasePoint_zero
/-- info: 'TopComb.sphereBasePoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereBasePoint_zero

#check TopComb.circleRotate_snd_zero
/-- info: 'TopComb.circleRotate_snd_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotate_snd_zero

#check TopComb.circleRotate_inner
/-- info: 'TopComb.circleRotate_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotate_inner

#check TopComb.circleRotate_norm_sq
/-- info: 'TopComb.circleRotate_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotate_norm_sq

#check TopComb.circleRotate_add
/-- info: 'TopComb.circleRotate_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotate_add

#check TopComb.circleRotate_zero
/-- info: 'TopComb.circleRotate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotate_zero

#check TopComb.continuous_circleRotate
/-- info: 'TopComb.continuous_circleRotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleRotate

#check TopComb.orthogonalSucc_mem
/-- info: 'TopComb.orthogonalSucc_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalSucc_mem

#check TopComb.coe_orthogonalSucc
/-- info: 'TopComb.coe_orthogonalSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_orthogonalSucc

#check TopComb.orthogonalSucc_smul_basePoint
/-- info: 'TopComb.orthogonalSucc_smul_basePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalSucc_smul_basePoint

#check TopComb.orthogonalSucc_smul_zero
/-- info: 'TopComb.orthogonalSucc_smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalSucc_smul_zero

#check TopComb.continuous_orthogonalSucc
/-- info: 'TopComb.continuous_orthogonalSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalSucc

#check TopComb.circleRotate_smul
/-- info: 'TopComb.circleRotate_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleRotate_smul

#check TopComb.TangentDisk.val_rotate
/-- info: 'TopComb.TangentDisk.val_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.val_rotate

#check TopComb.TangentDisk.rotate_add
/-- info: 'TopComb.TangentDisk.rotate_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.rotate_add

#check TopComb.TangentDisk.rotate_zero
/-- info: 'TopComb.TangentDisk.rotate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.rotate_zero

#check TopComb.TangentDisk.continuous_rotate
/-- info: 'TopComb.TangentDisk.continuous_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_rotate

#check TopComb.TangentDisk.rotateHomeomorph_apply
/-- info: 'TopComb.TangentDisk.rotateHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.rotateHomeomorph_apply

#check TopComb.TangentDisk.rotateHomeomorph_symm_apply
/-- info: 'TopComb.TangentDisk.rotateHomeomorph_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.rotateHomeomorph_symm_apply

#check TopComb.TangentDisk.isUnit_rotate_iff
/-- info: 'TopComb.TangentDisk.isUnit_rotate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isUnit_rotate_iff

#check TopComb.TangentDisk.rotate_smul
/-- info: 'TopComb.TangentDisk.rotate_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.rotate_smul

#check TopComb.TangentDisk.height_rotate
/-- info: 'TopComb.TangentDisk.height_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.height_rotate

#check TopComb.TangentDisk.height_sq_add_le
/-- info: 'TopComb.TangentDisk.height_sq_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.height_sq_add_le

#check TopComb.TangentDisk.cos_nodeAngle_sub_le
/-- info: 'TopComb.TangentDisk.cos_nodeAngle_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.cos_nodeAngle_sub_le

#check TopComb.TangentDisk.nodeScale_pos
/-- info: 'TopComb.TangentDisk.nodeScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeScale_pos

#check TopComb.TangentDisk.isOpenEmbedding_nodeChart
/-- info: 'TopComb.TangentDisk.isOpenEmbedding_nodeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isOpenEmbedding_nodeChart

#check TopComb.TangentDisk.continuous_nodeChart
/-- info: 'TopComb.TangentDisk.continuous_nodeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_nodeChart

#check TopComb.TangentDisk.nodeChart_injective
/-- info: 'TopComb.TangentDisk.nodeChart_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeChart_injective

#check TopComb.TangentDisk.isUnit_nodeChart_iff
/-- info: 'TopComb.TangentDisk.isUnit_nodeChart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isUnit_nodeChart_iff

#check TopComb.TangentDisk.nodeChart_smul
/-- info: 'TopComb.TangentDisk.nodeChart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeChart_smul

#check TopComb.TangentDisk.height_nodeChart
/-- info: 'TopComb.TangentDisk.height_nodeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.height_nodeChart

#check TopComb.TangentDisk.nodeChart_disjoint
/-- info: 'TopComb.TangentDisk.nodeChart_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeChart_disjoint

#check TopComb.t2Space_quotient_of_isClosed_rel
/-- info: 'TopComb.t2Space_quotient_of_isClosed_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_quotient_of_isClosed_rel

#check TopComb.PlumbingDisk.norm_le
/-- info: 'TopComb.PlumbingDisk.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingDisk.norm_le

#check TopComb.PlumbingDisk.norm_le_two
/-- info: 'TopComb.PlumbingDisk.norm_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingDisk.norm_le_two

#check TopComb.nodeChart_eq_nodeChart
/-- info: 'TopComb.nodeChart_eq_nodeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nodeChart_eq_nodeChart

#check TopComb.GraphGlue.symm
/-- info: 'TopComb.GraphGlue.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphGlue.symm

#check TopComb.GraphGlue.ne
/-- info: 'TopComb.GraphGlue.ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphGlue.ne

#check TopComb.GraphGlue.right_unique
/-- info: 'TopComb.GraphGlue.right_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphGlue.right_unique

#check TopComb.GraphGlue.smul
/-- info: 'TopComb.GraphGlue.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphGlue.smul

#check TopComb.GraphGlue.isClosed
/-- info: 'TopComb.GraphGlue.isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphGlue.isClosed

#check TopComb.GraphPlumbing.isQuotientMap_mk
/-- info: 'TopComb.GraphPlumbing.isQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isQuotientMap_mk

#check TopComb.GraphPlumbing.continuous_mk
/-- info: 'TopComb.GraphPlumbing.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.continuous_mk

#check TopComb.GraphPlumbing.surjective_mk
/-- info: 'TopComb.GraphPlumbing.surjective_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.surjective_mk

#check TopComb.GraphPlumbing.mk_eq_iff
/-- info: 'TopComb.GraphPlumbing.mk_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.mk_eq_iff

#check TopComb.GraphPlumbing.mk_nodeChart
/-- info: 'TopComb.GraphPlumbing.mk_nodeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.mk_nodeChart

#check TopComb.GraphPlumbing.piece_injective
/-- info: 'TopComb.GraphPlumbing.piece_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_injective

#check TopComb.GraphPlumbing.continuous_piece
/-- info: 'TopComb.GraphPlumbing.continuous_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.continuous_piece

#check TopComb.GraphPlumbing.isClosedEmbedding_piece
/-- info: 'TopComb.GraphPlumbing.isClosedEmbedding_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isClosedEmbedding_piece

#check TopComb.GraphPlumbing.exists_piece
/-- info: 'TopComb.GraphPlumbing.exists_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.exists_piece

#check TopComb.GraphPlumbing.piece_nodeChart
/-- info: 'TopComb.GraphPlumbing.piece_nodeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_nodeChart

#check TopComb.GraphPlumbing.piece_eq_piece_iff
/-- info: 'TopComb.GraphPlumbing.piece_eq_piece_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_eq_piece_iff

#check TopComb.GraphPlumbing.smul_mk
/-- info: 'TopComb.GraphPlumbing.smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.smul_mk

#check TopComb.GraphPlumbing.smul_piece
/-- info: 'TopComb.GraphPlumbing.smul_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.smul_piece

#check TopComb.GraphPlumbing.isOpen_openNode
/-- info: 'TopComb.GraphPlumbing.isOpen_openNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpen_openNode

#check TopComb.GraphPlumbing.nodeChart_mem_openNode_iff
/-- info: 'TopComb.GraphPlumbing.nodeChart_mem_openNode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.nodeChart_mem_openNode_iff

#check TopComb.GraphPlumbing.piece_mem_boundary_iff
/-- info: 'TopComb.GraphPlumbing.piece_mem_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_mem_boundary_iff

#check TopComb.GraphPlumbing.isClosed_boundary
/-- info: 'TopComb.GraphPlumbing.isClosed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isClosed_boundary

#check TopComb.GraphPlumbing.smul_mem_boundary
/-- info: 'TopComb.GraphPlumbing.smul_mem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.smul_mem_boundary

#check TopComb.GraphPlumbingBoundary.val_injective
/-- info: 'TopComb.GraphPlumbingBoundary.val_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.val_injective

#check TopComb.GraphPlumbingBoundary.continuous_val
/-- info: 'TopComb.GraphPlumbingBoundary.continuous_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.continuous_val

#check TopComb.GraphPlumbingBoundary.val_mem
/-- info: 'TopComb.GraphPlumbingBoundary.val_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.val_mem

#check TopComb.GraphPlumbingBoundary.val_smul
/-- info: 'TopComb.GraphPlumbingBoundary.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.val_smul

#check TopComb.IsBordered.of_isOpenEmbedding
/-- info: 'TopComb.IsBordered.of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBordered.of_isOpenEmbedding

#check TopComb.IsBordered.congr
/-- info: 'TopComb.IsBordered.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBordered.congr

#check TopComb.IsBordered.of_forall_exists
/-- info: 'TopComb.IsBordered.of_forall_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBordered.of_forall_exists

#check TopComb.IsBordered.closedBall
/-- info: 'TopComb.IsBordered.closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBordered.closedBall

#check TopComb.IsBordered.euclideanSpace
/-- info: 'TopComb.IsBordered.euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBordered.euclideanSpace

#check TopComb.IsBordered.prod_euclideanSpace
/-- info: 'TopComb.IsBordered.prod_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBordered.prod_euclideanSpace

#check TopComb.isLocallyEuclideanAt_manifoldBoundary
/-- info: 'TopComb.isLocallyEuclideanAt_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_manifoldBoundary

#check TopComb.min_mul_max_inv
/-- info: 'TopComb.min_mul_max_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.min_mul_max_inv

#check TopComb.min_div_mul
/-- info: 'TopComb.min_div_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.min_div_mul

#check TopComb.unstraighten_straighten
/-- info: 'TopComb.unstraighten_straighten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unstraighten_straighten

#check TopComb.straighten_unstraighten
/-- info: 'TopComb.straighten_unstraighten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighten_unstraighten

#check TopComb.isOpen_cornerPart
/-- info: 'TopComb.isOpen_cornerPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_cornerPart

#check TopComb.isOpen_straightPart
/-- info: 'TopComb.isOpen_straightPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_straightPart

#check TopComb.isBordered_cornerSet
/-- info: 'TopComb.isBordered_cornerSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBordered_cornerSet

#check TopComb.isBordered_tangentDisk
/-- info: 'TopComb.isBordered_tangentDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBordered_tangentDisk

#check TopComb.GraphPlumbing.edgeMap_of_snd
/-- info: 'TopComb.GraphPlumbing.edgeMap_of_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.edgeMap_of_snd

#check TopComb.GraphPlumbing.edgeMap_of_fst
/-- info: 'TopComb.GraphPlumbing.edgeMap_of_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.edgeMap_of_fst

#check TopComb.GraphPlumbing.continuous_edgeMap
/-- info: 'TopComb.GraphPlumbing.continuous_edgeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.continuous_edgeMap

#check TopComb.GraphPlumbing.eq_of_edgeMap_eq
/-- info: 'TopComb.GraphPlumbing.eq_of_edgeMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.eq_of_edgeMap_eq

#check TopComb.GraphPlumbing.injective_edgeMap
/-- info: 'TopComb.GraphPlumbing.injective_edgeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.injective_edgeMap

#check TopComb.GraphPlumbing.isOpen_cornerBall
/-- info: 'TopComb.GraphPlumbing.isOpen_cornerBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpen_cornerBall

#check TopComb.GraphPlumbing.piece_mem_image_edgeMap_iff
/-- info: 'TopComb.GraphPlumbing.piece_mem_image_edgeMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_mem_image_edgeMap_iff

#check TopComb.GraphPlumbing.isOpen_image_edgeMap
/-- info: 'TopComb.GraphPlumbing.isOpen_image_edgeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpen_image_edgeMap

#check TopComb.GraphPlumbing.isCompact_cornerClosedBall
/-- info: 'TopComb.GraphPlumbing.isCompact_cornerClosedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isCompact_cornerClosedBall

#check TopComb.GraphPlumbing.isEmbedding_edgeMap
/-- info: 'TopComb.GraphPlumbing.isEmbedding_edgeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isEmbedding_edgeMap

#check TopComb.GraphPlumbing.cornerBall_subset
/-- info: 'TopComb.GraphPlumbing.cornerBall_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.cornerBall_subset

#check TopComb.GraphPlumbing.range_edgeMap_cornerBall
/-- info: 'TopComb.GraphPlumbing.range_edgeMap_cornerBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.range_edgeMap_cornerBall

#check TopComb.GraphPlumbing.isEmbedding_edgeMap_cornerBall
/-- info: 'TopComb.GraphPlumbing.isEmbedding_edgeMap_cornerBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isEmbedding_edgeMap_cornerBall

#check TopComb.GraphPlumbing.isOpenEmbedding_edgeMap
/-- info: 'TopComb.GraphPlumbing.isOpenEmbedding_edgeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpenEmbedding_edgeMap

#check TopComb.GraphPlumbing.edgeMap_mem_boundary_iff
/-- info: 'TopComb.GraphPlumbing.edgeMap_mem_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.edgeMap_mem_boundary_iff

#check TopComb.GraphPlumbing.isOpen_freePart
/-- info: 'TopComb.GraphPlumbing.isOpen_freePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpen_freePart

#check TopComb.GraphPlumbing.isOpenEmbedding_freePart
/-- info: 'TopComb.GraphPlumbing.isOpenEmbedding_freePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpenEmbedding_freePart

#check TopComb.GraphPlumbing.isBordered
/-- info: 'TopComb.GraphPlumbing.isBordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isBordered

#check TopComb.GraphPlumbingBoundary.isLocallyEuclidean
/-- info: 'TopComb.GraphPlumbingBoundary.isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.isLocallyEuclidean

#check TopComb.padSnoc_castSucc
/-- info: 'TopComb.padSnoc_castSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.padSnoc_castSucc

#check TopComb.padSnoc_last
/-- info: 'TopComb.padSnoc_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.padSnoc_last

#check TopComb.padSnoc_injective
/-- info: 'TopComb.padSnoc_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.padSnoc_injective

#check TopComb.inner_padSnoc
/-- info: 'TopComb.inner_padSnoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_padSnoc

#check TopComb.norm_padSnoc
/-- info: 'TopComb.norm_padSnoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_padSnoc

#check TopComb.padSnoc_add
/-- info: 'TopComb.padSnoc_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.padSnoc_add

#check TopComb.padSnoc_sub
/-- info: 'TopComb.padSnoc_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.padSnoc_sub

#check TopComb.padSnoc_smul
/-- info: 'TopComb.padSnoc_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.padSnoc_smul

#check TopComb.padSnoc_sphereBasePoint
/-- info: 'TopComb.padSnoc_sphereBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.padSnoc_sphereBasePoint

#check TopComb.padSnoc_zero
/-- info: 'TopComb.padSnoc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.padSnoc_zero

#check TopComb.continuous_padSnoc
/-- info: 'TopComb.continuous_padSnoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_padSnoc

#check TopComb.exists_padSnoc
/-- info: 'TopComb.exists_padSnoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_padSnoc

#check TopComb.orthogonalSucc_lastReflection_smul_eq_iff
/-- info: 'TopComb.orthogonalSucc_lastReflection_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalSucc_lastReflection_smul_eq_iff

#check TopComb.TangentDisk.val_extend
/-- info: 'TopComb.TangentDisk.val_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.val_extend

#check TopComb.TangentDisk.extend_injective
/-- info: 'TopComb.TangentDisk.extend_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.extend_injective

#check TopComb.TangentDisk.continuous_extend
/-- info: 'TopComb.TangentDisk.continuous_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_extend

#check TopComb.TangentDisk.isUnit_extend_iff
/-- info: 'TopComb.TangentDisk.isUnit_extend_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isUnit_extend_iff

#check TopComb.TangentDisk.poleChart_extend
/-- info: 'TopComb.TangentDisk.poleChart_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.poleChart_extend

#check TopComb.TangentDisk.circleRotate_extend
/-- info: 'TopComb.TangentDisk.circleRotate_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.circleRotate_extend

#check TopComb.TangentDisk.rotate_extend
/-- info: 'TopComb.TangentDisk.rotate_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.rotate_extend

#check TopComb.TangentDisk.nodeChart_extend
/-- info: 'TopComb.TangentDisk.nodeChart_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeChart_extend

#check TopComb.TangentDisk.reflection_smul_eq_iff
/-- info: 'TopComb.TangentDisk.reflection_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.reflection_smul_eq_iff

#check TopComb.graphGlue_extend_iff
/-- info: 'TopComb.graphGlue_extend_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphGlue_extend_iff

#check TopComb.GraphPlumbing.extend_piece
/-- info: 'TopComb.GraphPlumbing.extend_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.extend_piece

#check TopComb.GraphPlumbing.continuous_extend
/-- info: 'TopComb.GraphPlumbing.continuous_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.continuous_extend

#check TopComb.GraphPlumbing.extend_injective
/-- info: 'TopComb.GraphPlumbing.extend_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.extend_injective

#check TopComb.GraphPlumbing.range_extend
/-- info: 'TopComb.GraphPlumbing.range_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.range_extend

#check TopComb.GraphPlumbing.fixedPointsHomeomorph_apply
/-- info: 'TopComb.GraphPlumbing.fixedPointsHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.fixedPointsHomeomorph_apply

#check TopComb.GraphPlumbing.extend_mem_boundary_iff
/-- info: 'TopComb.GraphPlumbing.extend_mem_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.extend_mem_boundary_iff

#check TopComb.eq_of_adj_of_adj
/-- info: 'TopComb.eq_of_adj_of_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_adj_of_adj

#check TopComb.isTree_induction
/-- info: 'TopComb.isTree_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTree_induction

#check TopComb.simplyConnectedSpace_Ioo
/-- info: 'TopComb.simplyConnectedSpace_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_Ioo

#check TopComb.simplyConnectedSpace_shell
/-- info: 'TopComb.simplyConnectedSpace_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_shell

#check TopComb.TangentDisk.simplyConnectedSpace_unitVectors
/-- info: 'TopComb.TangentDisk.simplyConnectedSpace_unitVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.simplyConnectedSpace_unitVectors

#check TopComb.TangentDisk.mem_range_nodeUnit_iff
/-- info: 'TopComb.TangentDisk.mem_range_nodeUnit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.mem_range_nodeUnit_iff

#check TopComb.TangentDisk.isOpenEmbedding_nodeUnit
/-- info: 'TopComb.TangentDisk.isOpenEmbedding_nodeUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isOpenEmbedding_nodeUnit

#check TopComb.TangentDisk.isOpen_freeUnit
/-- info: 'TopComb.TangentDisk.isOpen_freeUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isOpen_freeUnit

#check TopComb.TangentDisk.nodeUnit_mem_freeUnit_iff
/-- info: 'TopComb.TangentDisk.nodeUnit_mem_freeUnit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeUnit_mem_freeUnit_iff

#check TopComb.TangentDisk.simplyConnectedSpace_freeUnit
/-- info: 'TopComb.TangentDisk.simplyConnectedSpace_freeUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.simplyConnectedSpace_freeUnit

#check TopComb.simplyConnectedSpace_inter_union
/-- info: 'TopComb.simplyConnectedSpace_inter_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_inter_union

#check TopComb.GraphPlumbing.isOpen_freeRegion
/-- info: 'TopComb.GraphPlumbing.isOpen_freeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpen_freeRegion

#check TopComb.GraphPlumbing.piece_mem_freeRegion_iff
/-- info: 'TopComb.GraphPlumbing.piece_mem_freeRegion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_mem_freeRegion_iff

#check TopComb.GraphPlumbing.simplyConnectedSpace_freeRegion
/-- info: 'TopComb.GraphPlumbing.simplyConnectedSpace_freeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.simplyConnectedSpace_freeRegion

#check TopComb.GraphPlumbing.simplyConnectedSpace_edgeRegion
/-- info: 'TopComb.GraphPlumbing.simplyConnectedSpace_edgeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.simplyConnectedSpace_edgeRegion

#check TopComb.GraphPlumbing.isPathConnected_edgeRegion_inter
/-- info: 'TopComb.GraphPlumbing.isPathConnected_edgeRegion_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isPathConnected_edgeRegion_inter

#check TopComb.GraphPlumbing.edgeRegion_comm
/-- info: 'TopComb.GraphPlumbing.edgeRegion_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.edgeRegion_comm

#check TopComb.GraphPlumbing.isOpen_treeRegion
/-- info: 'TopComb.GraphPlumbing.isOpen_treeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpen_treeRegion

#check TopComb.GraphPlumbing.treeRegion_univ
/-- info: 'TopComb.GraphPlumbing.treeRegion_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.treeRegion_univ

#check TopComb.GraphPlumbing.treeRegion_singleton
/-- info: 'TopComb.GraphPlumbing.treeRegion_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.treeRegion_singleton

#check TopComb.GraphPlumbing.treeRegion_insert
/-- info: 'TopComb.GraphPlumbing.treeRegion_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.treeRegion_insert

#check TopComb.GraphPlumbing.treeRegion_inter_edgeRegion
/-- info: 'TopComb.GraphPlumbing.treeRegion_inter_edgeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.treeRegion_inter_edgeRegion

#check TopComb.GraphPlumbing.treeRegion_union_inter_freeRegion
/-- info: 'TopComb.GraphPlumbing.treeRegion_union_inter_freeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.treeRegion_union_inter_freeRegion

#check TopComb.GraphPlumbingBoundary.simplyConnectedSpace
/-- info: 'TopComb.GraphPlumbingBoundary.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.simplyConnectedSpace

#check TopComb.TangentDisk.val_shrink
/-- info: 'TopComb.TangentDisk.val_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.val_shrink

#check TopComb.TangentDisk.continuous_shrink
/-- info: 'TopComb.TangentDisk.continuous_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_shrink

#check TopComb.TangentDisk.simplyConnectedSpace_of_not_isUnit
/-- info: 'TopComb.TangentDisk.simplyConnectedSpace_of_not_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.simplyConnectedSpace_of_not_isUnit

#check TopComb.GraphPlumbing.isOpen_coreRegion
/-- info: 'TopComb.GraphPlumbing.isOpen_coreRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isOpen_coreRegion

#check TopComb.GraphPlumbing.simplyConnectedSpace_coreRegion
/-- info: 'TopComb.GraphPlumbing.simplyConnectedSpace_coreRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.simplyConnectedSpace_coreRegion

#check TopComb.GraphPlumbing.simplyConnectedSpace_image_edgeMap
/-- info: 'TopComb.GraphPlumbing.simplyConnectedSpace_image_edgeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.simplyConnectedSpace_image_edgeMap

#check TopComb.GraphPlumbing.norm_smul_le
/-- info: 'TopComb.GraphPlumbing.norm_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.norm_smul_le

#check TopComb.GraphPlumbing.simplyConnectedSpace_edgeRegion_plumbing
/-- info: 'TopComb.GraphPlumbing.simplyConnectedSpace_edgeRegion_plumbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.simplyConnectedSpace_edgeRegion_plumbing

#check TopComb.GraphPlumbing.isPathConnected_edgeRegion_inter_coreRegion
/-- info: 'TopComb.GraphPlumbing.isPathConnected_edgeRegion_inter_coreRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isPathConnected_edgeRegion_inter_coreRegion

#check TopComb.GraphPlumbing.freeRegion_subset
/-- info: 'TopComb.GraphPlumbing.freeRegion_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.freeRegion_subset

#check TopComb.GraphPlumbing.openRegion_inter_edgeRegion
/-- info: 'TopComb.GraphPlumbing.openRegion_inter_edgeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.openRegion_inter_edgeRegion

#check TopComb.GraphPlumbing.openRegion_union_inter_coreRegion
/-- info: 'TopComb.GraphPlumbing.openRegion_union_inter_coreRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.openRegion_union_inter_coreRegion

#check TopComb.GraphPlumbing.simplyConnectedSpace
/-- info: 'TopComb.GraphPlumbing.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.simplyConnectedSpace

#check TopComb.pull_pull
/-- info: 'TopComb.pull_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_pull

#check TopComb.pull_congr
/-- info: 'TopComb.pull_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_congr

#check TopComb.pull_id
/-- info: 'TopComb.pull_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_id

#check TopComb.pull_eq_of_homotopy
/-- info: 'TopComb.pull_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_eq_of_homotopy

#check TopComb.bijective_pull_homeomorph
/-- info: 'TopComb.bijective_pull_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_homeomorph

#check TopComb.subsingleton_coh_univ
/-- info: 'TopComb.subsingleton_coh_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_univ

#check TopComb.pull_eq_zero
/-- info: 'TopComb.pull_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_eq_zero

#check TopComb.subsingleton_coh_point
/-- info: 'TopComb.subsingleton_coh_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_point

#check TopComb.pull_const
/-- info: 'TopComb.pull_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_const

#check TopComb.exact_pull
/-- info: 'TopComb.exact_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_pull

#check TopComb.exists_connecting
/-- info: 'TopComb.exists_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_connecting

#check TopComb.bijective_pull_of_union
/-- info: 'TopComb.bijective_pull_of_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_of_union

#check TopComb.isGen_one
/-- info: 'TopComb.isGen_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGen_one

#check TopComb.IsGen.map
/-- info: 'TopComb.IsGen.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGen.map

#check TopComb.IsGen.of_map
/-- info: 'TopComb.IsGen.of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGen.of_map

#check TopComb.IsGen.neg
/-- info: 'TopComb.IsGen.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGen.neg

#check TopComb.IsGen.smul_eq_zero
/-- info: 'TopComb.IsGen.smul_eq_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGen.smul_eq_zero

#check TopComb.IsGen.exists_eq_smul
/-- info: 'TopComb.IsGen.exists_eq_smul' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGen.exists_eq_smul

#check TopComb.isGen_intCoeff
/-- info: 'TopComb.isGen_intCoeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGen_intCoeff

#check TopComb.bijective_pull_zero
/-- info: 'TopComb.bijective_pull_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_zero

#check TopComb.exists_isGen_point
/-- info: 'TopComb.exists_isGen_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isGen_point

#check TopComb.exists_isGen_zero
/-- info: 'TopComb.exists_isGen_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isGen_zero

#check TopComb.bijective_pull_zero_of_pathConnected
/-- info: 'TopComb.bijective_pull_zero_of_pathConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_zero_of_pathConnected

#check TopComb.subsingleton_coh_contractible
/-- info: 'TopComb.subsingleton_coh_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_contractible

#check TopComb.finrank_euclidean_succ
/-- info: 'TopComb.finrank_euclidean_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_euclidean_succ

#check TopComb.subsingleton_coh_disk
/-- info: 'TopComb.subsingleton_coh_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_disk

#check TopComb.exists_isGen_disk
/-- info: 'TopComb.exists_isGen_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isGen_disk

#check TopComb.continuous_sideIncl
/-- info: 'TopComb.continuous_sideIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sideIncl

#check TopComb.sideIncl_subset
/-- info: 'TopComb.sideIncl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sideIncl_subset

#check TopComb.continuous_diskScale
/-- info: 'TopComb.continuous_diskScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_diskScale

#check TopComb.diskScale_zero
/-- info: 'TopComb.diskScale_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskScale_zero

#check TopComb.diskScale_one
/-- info: 'TopComb.diskScale_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskScale_one

#check TopComb.squareSide_subset
/-- info: 'TopComb.squareSide_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareSide_subset

#check TopComb.centre_subset
/-- info: 'TopComb.centre_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.centre_subset

#check TopComb.continuous_centre
/-- info: 'TopComb.continuous_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_centre

#check TopComb.continuous_squareSlide
/-- info: 'TopComb.continuous_squareSlide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_squareSlide

#check TopComb.pull_centre
/-- info: 'TopComb.pull_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_centre

#check TopComb.bijective_pull_sideIncl_centre
/-- info: 'TopComb.bijective_pull_sideIncl_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_sideIncl_centre

#check TopComb.pull_sideIncl_eq
/-- info: 'TopComb.pull_sideIncl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_sideIncl_eq

#check TopComb.bijective_pull_sideIncl
/-- info: 'TopComb.bijective_pull_sideIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_sideIncl

#check TopComb.subsingleton_coh_squareSide
/-- info: 'TopComb.subsingleton_coh_squareSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_squareSide

#check TopComb.exists_homeomorph_square
/-- info: 'TopComb.exists_homeomorph_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_square

#check TopComb.subsingleton_coh_squareBoundary
/-- info: 'TopComb.subsingleton_coh_squareBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_squareBoundary

#check TopComb.exists_isGen_square
/-- info: 'TopComb.exists_isGen_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isGen_square

#check TopComb.bijective_pull_two
/-- info: 'TopComb.bijective_pull_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_two

#check TopComb.subsingleton_coh_two
/-- info: 'TopComb.subsingleton_coh_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_two

#check TopComb.bijective_pull_piece
/-- info: 'TopComb.bijective_pull_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_piece

#check TopComb.exists_isGen_two_top
/-- info: 'TopComb.exists_isGen_two_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isGen_two_top

#check TopComb.subsingleton_coh_two_unit
/-- info: 'TopComb.subsingleton_coh_two_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_two_unit

#check TopComb.bijective_pull_forget
/-- info: 'TopComb.bijective_pull_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_forget

#check TopComb.swap_preimage_side
/-- info: 'TopComb.swap_preimage_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.swap_preimage_side

#check TopComb.bijective_pull_swap
/-- info: 'TopComb.bijective_pull_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_swap

#check TopComb.subsingleton_coh_squareFront
/-- info: 'TopComb.subsingleton_coh_squareFront' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coh_squareFront

#check TopComb.TangentDisk.nodeChart_zero_base
/-- info: 'TopComb.TangentDisk.nodeChart_zero_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeChart_zero_base

#check TopComb.TangentDisk.continuous_nodeDisk
/-- info: 'TopComb.TangentDisk.continuous_nodeDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_nodeDisk

#check TopComb.TangentDisk.isClosedEmbedding_nodeDisk
/-- info: 'TopComb.TangentDisk.isClosedEmbedding_nodeDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isClosedEmbedding_nodeDisk

#check TopComb.TangentDisk.isUnit_nodeDisk_iff
/-- info: 'TopComb.TangentDisk.isUnit_nodeDisk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isUnit_nodeDisk_iff

#check TopComb.TangentDisk.continuous_rotate_const
/-- info: 'TopComb.TangentDisk.continuous_rotate_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_rotate_const

#check TopComb.TangentDisk.reflect_injective
/-- info: 'TopComb.TangentDisk.reflect_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.reflect_injective

#check TopComb.TangentDisk.isClosedEmbedding_outerDisk
/-- info: 'TopComb.TangentDisk.isClosedEmbedding_outerDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isClosedEmbedding_outerDisk

#check TopComb.TangentDisk.isUnit_outerDisk_iff
/-- info: 'TopComb.TangentDisk.isUnit_outerDisk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isUnit_outerDisk_iff

#check TopComb.TangentDisk.norm_mul_norm_of_reflect
/-- info: 'TopComb.TangentDisk.norm_mul_norm_of_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.norm_mul_norm_of_reflect

#check TopComb.TangentDisk.range_outerDisk
/-- info: 'TopComb.TangentDisk.range_outerDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.range_outerDisk

#check TopComb.TangentDisk.nodeDisk_mem_range_outerDisk_iff
/-- info: 'TopComb.TangentDisk.nodeDisk_mem_range_outerDisk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeDisk_mem_range_outerDisk_iff

#check TopComb.TangentDisk.range_nodeDisk_union
/-- info: 'TopComb.TangentDisk.range_nodeDisk_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.range_nodeDisk_union

#check TopComb.TangentDisk.outerDisk_mem_range_nodeDisk_iff
/-- info: 'TopComb.TangentDisk.outerDisk_mem_range_nodeDisk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.outerDisk_mem_range_nodeDisk_iff

#check TopComb.TangentDisk.isClosed_unitSet
/-- info: 'TopComb.TangentDisk.isClosed_unitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isClosed_unitSet

#check TopComb.TangentDisk.nodeDisk_preimage_unitSet
/-- info: 'TopComb.TangentDisk.nodeDisk_preimage_unitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeDisk_preimage_unitSet

#check TopComb.TangentDisk.outerDisk_preimage_unitSet
/-- info: 'TopComb.TangentDisk.outerDisk_preimage_unitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.outerDisk_preimage_unitSet

#check TopComb.TangentDisk.bijective_pull_nodeDisk
/-- info: 'TopComb.TangentDisk.bijective_pull_nodeDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.bijective_pull_nodeDisk

#check TopComb.TangentDisk.bijective_pull_outerDisk
/-- info: 'TopComb.TangentDisk.bijective_pull_outerDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.bijective_pull_outerDisk

#check TopComb.TangentDisk.exists_isGen_unit
/-- info: 'TopComb.TangentDisk.exists_isGen_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.exists_isGen_unit

#check TopComb.TangentDisk.exists_isGen_unit_top
/-- info: 'TopComb.TangentDisk.exists_isGen_unit_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.exists_isGen_unit_top

#check TopComb.TangentDisk.subsingleton_coh_unit
/-- info: 'TopComb.TangentDisk.subsingleton_coh_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.subsingleton_coh_unit

#check TopComb.TangentDisk.nodeDisk_preimage_range
/-- info: 'TopComb.TangentDisk.nodeDisk_preimage_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nodeDisk_preimage_range

#check TopComb.TangentDisk.bijective_pull_nodeDisk_outer
/-- info: 'TopComb.TangentDisk.bijective_pull_nodeDisk_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.bijective_pull_nodeDisk_outer

#check TopComb.TangentDisk.bijective_pull_forget_outer
/-- info: 'TopComb.TangentDisk.bijective_pull_forget_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.bijective_pull_forget_outer

#check TopComb.TangentDisk.subsingleton_coh_bundle
/-- info: 'TopComb.TangentDisk.subsingleton_coh_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.subsingleton_coh_bundle

#check TopComb.TangentDisk.collapse_eq
/-- info: 'TopComb.TangentDisk.collapse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.collapse_eq

#check TopComb.TangentDisk.bijective_collapse
/-- info: 'TopComb.TangentDisk.bijective_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.bijective_collapse

#check TopComb.TangentDisk.exists_isGen_bundle
/-- info: 'TopComb.TangentDisk.exists_isGen_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.exists_isGen_bundle

#check TopComb.TangentDisk.continuous_rotate_uncurry
/-- info: 'TopComb.TangentDisk.continuous_rotate_uncurry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_rotate_uncurry

#check TopComb.TangentDisk.pull_nodeDisk_eq
/-- info: 'TopComb.TangentDisk.pull_nodeDisk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.pull_nodeDisk_eq

#check TopComb.TangentDisk.collapse_eq_collapse
/-- info: 'TopComb.TangentDisk.collapse_eq_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.collapse_eq_collapse

#check TopComb.GraphPlumbing.unitPart_univ
/-- info: 'TopComb.GraphPlumbing.unitPart_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.unitPart_univ

#check TopComb.GraphPlumbing.unitPart_anti
/-- info: 'TopComb.GraphPlumbing.unitPart_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.unitPart_anti

#check TopComb.GraphPlumbing.unitPart_insert
/-- info: 'TopComb.GraphPlumbing.unitPart_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.unitPart_insert

#check TopComb.GraphPlumbing.piece_mem_unitPart_singleton_self
/-- info: 'TopComb.GraphPlumbing.piece_mem_unitPart_singleton_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_mem_unitPart_singleton_self

#check TopComb.GraphPlumbing.piece_mem_unitPart_singleton
/-- info: 'TopComb.GraphPlumbing.piece_mem_unitPart_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_mem_unitPart_singleton

#check TopComb.GraphPlumbing.isClosed_unitPart_singleton
/-- info: 'TopComb.GraphPlumbing.isClosed_unitPart_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isClosed_unitPart_singleton

#check TopComb.GraphPlumbing.isClosed_unitPart
/-- info: 'TopComb.GraphPlumbing.isClosed_unitPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isClosed_unitPart

#check TopComb.GraphPlumbing.piece_preimage_unitPart
/-- info: 'TopComb.GraphPlumbing.piece_preimage_unitPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_preimage_unitPart

#check TopComb.GraphPlumbing.unitPart_union_range
/-- info: 'TopComb.GraphPlumbing.unitPart_union_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.unitPart_union_range

#check TopComb.GraphPlumbing.bijective_pull_piece_unit
/-- info: 'TopComb.GraphPlumbing.bijective_pull_piece_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.bijective_pull_piece_unit

#check TopComb.GraphPlumbing.isClosedEmbedding_outerPiece
/-- info: 'TopComb.GraphPlumbing.isClosedEmbedding_outerPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isClosedEmbedding_outerPiece

#check TopComb.GraphPlumbing.outerPiece_mem
/-- info: 'TopComb.GraphPlumbing.outerPiece_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.outerPiece_mem

#check TopComb.GraphPlumbing.outerPiece_preimage
/-- info: 'TopComb.GraphPlumbing.outerPiece_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.outerPiece_preimage

#check TopComb.GraphPlumbing.unitPart_union_outerPiece
/-- info: 'TopComb.GraphPlumbing.unitPart_union_outerPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.unitPart_union_outerPiece

#check TopComb.GraphPlumbing.pull_extendClass
/-- info: 'TopComb.GraphPlumbing.pull_extendClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.pull_extendClass

#check TopComb.GraphPlumbing.unitPart_subset_singleton
/-- info: 'TopComb.GraphPlumbing.unitPart_subset_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.unitPart_subset_singleton

#check TopComb.GraphPlumbing.classIn_of_mem
/-- info: 'TopComb.GraphPlumbing.classIn_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.classIn_of_mem

#check TopComb.GraphPlumbing.classIn_of_notMem
/-- info: 'TopComb.GraphPlumbing.classIn_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.classIn_of_notMem

#check TopComb.GraphPlumbing.pull_classIn
/-- info: 'TopComb.GraphPlumbing.pull_classIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.pull_classIn

#check TopComb.GraphPlumbing.relativeClasses_singleton
/-- info: 'TopComb.GraphPlumbing.relativeClasses_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.relativeClasses_singleton

#check TopComb.GraphPlumbing.relativeClasses_insert
/-- info: 'TopComb.GraphPlumbing.relativeClasses_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.relativeClasses_insert

#check TopComb.GraphPlumbing.relative_classes
/-- info: 'TopComb.GraphPlumbing.relative_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.relative_classes

#check TopComb.GraphPlumbing.isClosed_copies
/-- info: 'TopComb.GraphPlumbing.isClosed_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.isClosed_copies

#check TopComb.GraphPlumbing.copies_univ
/-- info: 'TopComb.GraphPlumbing.copies_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.copies_univ

#check TopComb.GraphPlumbing.copies_insert
/-- info: 'TopComb.GraphPlumbing.copies_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.copies_insert

#check TopComb.GraphPlumbing.copies_singleton
/-- info: 'TopComb.GraphPlumbing.copies_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.copies_singleton

#check TopComb.GraphPlumbing.copies_mono
/-- info: 'TopComb.GraphPlumbing.copies_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.copies_mono

#check TopComb.GraphPlumbing.piece_preimage_copies
/-- info: 'TopComb.GraphPlumbing.piece_preimage_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.piece_preimage_copies

#check TopComb.GraphPlumbing.pathConnectedSpace
/-- info: 'TopComb.GraphPlumbing.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.pathConnectedSpace

#check TopComb.GraphPlumbing.exists_isGen_coh_zero
/-- info: 'TopComb.GraphPlumbing.exists_isGen_coh_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.exists_isGen_coh_zero

#check TopComb.GraphPlumbing.absoluteClasses_univ
/-- info: 'TopComb.GraphPlumbing.absoluteClasses_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.absoluteClasses_univ

#check TopComb.GraphPlumbing.subsingleton_coh_nodeDisk
/-- info: 'TopComb.GraphPlumbing.subsingleton_coh_nodeDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.subsingleton_coh_nodeDisk

#check TopComb.GraphPlumbing.absoluteClasses_of_insert
/-- info: 'TopComb.GraphPlumbing.absoluteClasses_of_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.absoluteClasses_of_insert

#check TopComb.GraphPlumbing.absoluteClasses_singleton
/-- info: 'TopComb.GraphPlumbing.absoluteClasses_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.absoluteClasses_singleton

#check TopComb.GraphPlumbing.subsingleton_coh
/-- info: 'TopComb.GraphPlumbing.subsingleton_coh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.subsingleton_coh

#check TopComb.GraphPlumbing.restrict_apply
/-- info: 'TopComb.GraphPlumbing.restrict_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.restrict_apply

#check TopComb.GraphPlumbing.bijective_restrict
/-- info: 'TopComb.GraphPlumbing.bijective_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.bijective_restrict

#check TopComb.exists_signs
/-- info: 'TopComb.exists_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_signs

#check TopComb.bijective_pull_of_eq
/-- info: 'TopComb.bijective_pull_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_of_eq

#check TopComb.GraphPlumbing.boundary_subset
/-- info: 'TopComb.GraphPlumbing.boundary_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.boundary_subset

#check TopComb.GraphPlumbing.boundary_classes
/-- info: 'TopComb.GraphPlumbing.boundary_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.boundary_classes

#check TopComb.GraphPlumbing.exists_edge_sign
/-- info: 'TopComb.GraphPlumbing.exists_edge_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.exists_edge_sign

#check TopComb.GraphPlumbing.restrict_thomClass
/-- info: 'TopComb.GraphPlumbing.restrict_thomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.restrict_thomClass

#check TopComb.GraphPlumbing.exists_normalizing_signs
/-- info: 'TopComb.GraphPlumbing.exists_normalizing_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.exists_normalizing_signs

#check TopComb.GraphPlumbing.exists_bases
/-- info: 'TopComb.GraphPlumbing.exists_bases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbing.exists_bases

#check TopComb.nonempty_ext_intCoeff
/-- info: 'TopComb.nonempty_ext_intCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_ext_intCoeff

#check TopComb.nonempty_coh_equiv_ext_prod
/-- info: 'TopComb.nonempty_coh_equiv_ext_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_coh_equiv_ext_prod

#check TopComb.nonempty_coh_sigmaSpace_two
/-- info: 'TopComb.nonempty_coh_sigmaSpace_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_coh_sigmaSpace_two

#check TopComb.TangentDisk.nonempty_coh_unitVectors
/-- info: 'TopComb.TangentDisk.nonempty_coh_unitVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.nonempty_coh_unitVectors

#check TopComb.TangentDisk.euler_eq
/-- info: 'TopComb.TangentDisk.euler_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.euler_eq

#check TopComb.nonempty_equiv_ker
/-- info: 'TopComb.nonempty_equiv_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equiv_ker

#check TopComb.nonempty_equiv_coker
/-- info: 'TopComb.nonempty_equiv_coker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equiv_coker

#check TopComb.bijective_of_exact
/-- info: 'TopComb.bijective_of_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_of_exact

#check TopComb.nonempty_ker_equiv
/-- info: 'TopComb.nonempty_ker_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_ker_equiv

#check TopComb.IsGen.nonempty_linearEquiv
/-- info: 'TopComb.IsGen.nonempty_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGen.nonempty_linearEquiv

#check TopComb.subsingleton_ker_rowMap
/-- info: 'TopComb.subsingleton_ker_rowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_ker_rowMap

#check TopComb.subsingleton_coker_rowMap_iff
/-- info: 'TopComb.subsingleton_coker_rowMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_coker_rowMap_iff

#check TopComb.GraphPlumbingBoundary.exact_sequence
/-- info: 'TopComb.GraphPlumbingBoundary.exact_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.exact_sequence

#check TopComb.GraphPlumbingBoundary.cohomology
/-- info: 'TopComb.GraphPlumbingBoundary.cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.cohomology

#check TopComb.GraphPlumbingBoundary.isIntCohomologySphere_iff
/-- info: 'TopComb.GraphPlumbingBoundary.isIntCohomologySphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.isIntCohomologySphere_iff

#check TopComb.isTree_eEight
/-- info: 'TopComb.isTree_eEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTree_eEight

#check TopComb.det_plumbingMatrix_eEight
/-- info: 'TopComb.det_plumbingMatrix_eEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_plumbingMatrix_eEight

#check TopComb.GraphPlumbingBoundary.isIntCohomologySphere_eEight
/-- info: 'TopComb.GraphPlumbingBoundary.isIntCohomologySphere_eEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.isIntCohomologySphere_eEight

#check TopComb.GraphPlumbingBoundary.nonempty_homeomorph_sphere_eEight
/-- info: 'TopComb.GraphPlumbingBoundary.nonempty_homeomorph_sphere_eEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphPlumbingBoundary.nonempty_homeomorph_sphere_eEight
