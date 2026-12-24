module

import TopComb.TransformationGroups.OverHigherDisksSpheres
import TopComb.TransformationGroups.OverHigherDisksGram
import TopComb.TransformationGroups.OverHigherDisksCone
import TopComb.TransformationGroups.OverHigherDisksInvariant
import TopComb.TransformationGroups.OverHigherDisksFrames
import TopComb.TransformationGroups.OverHigherDisksExhaust
import TopComb.TransformationGroups.OverHigherDisksClasses
import TopComb.TransformationGroups.OverHigherDisksTwisted
import TopComb.TransformationGroups.OverHigherDisksUnitary
import TopComb.TransformationGroups.OverHigherDisksDiagonal
import TopComb.TransformationGroups.OverHigherDisksFrameMaps
import TopComb.TransformationGroups.OverHigherDisksFramePaths
import TopComb.TransformationGroups.OverHigherDisksPairs
import TopComb.TransformationGroups.OverHigherDisksNormalizer
import TopComb.TransformationGroups.OverHigherDisksTrivial

/-! # Axiom audit of the library: `G`-spaces over higher disks

Prints the results of the `OverHigherDisks…` modules, used for Exercises V.8 and V.9 of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OverHigherDisks.lean`. -/

/-! ### `OverHigherDisksSpheres` -/

#check TopComb.sphereClass_mk
/-- info: 'TopComb.sphereClass_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClass_mk

#check TopComb.toSphere_sphereCube
/-- info: 'TopComb.toSphere_sphereCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSphere_sphereCube

#check TopComb.sphereClass_surjective
/-- info: 'TopComb.sphereClass_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClass_surjective

#check TopComb.bijective_sphereClass
/-- info: 'TopComb.bijective_sphereClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sphereClass

#check TopComb.antipodalMap_apply
/-- info: 'TopComb.antipodalMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalMap_apply

#check TopComb.antipodalMap_antipodalMap
/-- info: 'TopComb.antipodalMap_antipodalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalMap_antipodalMap

#check TopComb.Homotopic.antipodalMap
/-- info: 'TopComb.Homotopic.antipodalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Homotopic.antipodalMap

#check TopComb.normSq_add_normSq_of_mem_sphere
/-- info: 'TopComb.normSq_add_normSq_of_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normSq_add_normSq_of_mem_sphere

#check TopComb.norm_hopfVector
/-- info: 'TopComb.norm_hopfVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_hopfVector

#check TopComb.continuous_hopfVector
/-- info: 'TopComb.continuous_hopfVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_hopfVector

#check TopComb.hopfVector_smul
/-- info: 'TopComb.hopfVector_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfVector_smul

#check TopComb.hopfVector_hopfJ
/-- info: 'TopComb.hopfVector_hopfJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfVector_hopfJ

#check TopComb.hopfPath_zero
/-- info: 'TopComb.hopfPath_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfPath_zero

#check TopComb.hopfSphereMap_hopfPath_one
/-- info: 'TopComb.hopfSphereMap_hopfPath_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfSphereMap_hopfPath_one

#check TopComb.hopfProjectiveMap_mk
/-- info: 'TopComb.hopfProjectiveMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfProjectiveMap_mk

#check TopComb.continuous_hopfProjectiveMap
/-- info: 'TopComb.continuous_hopfProjectiveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_hopfProjectiveMap

#check TopComb.hopfVector_apply
/-- info: 'TopComb.hopfVector_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfVector_apply

#check TopComb.injective_hopfProjectiveMap
/-- info: 'TopComb.injective_hopfProjectiveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_hopfProjectiveMap

#check TopComb.surjective_hopfSphereMap
/-- info: 'TopComb.surjective_hopfSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_hopfSphereMap

#check TopComb.surjective_homotopyGroupMap_hopfSphereMap
/-- info: 'TopComb.surjective_homotopyGroupMap_hopfSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_homotopyGroupMap_hopfSphereMap

#check TopComb.simplyConnectedSpace_euclideanSphere
/-- info: 'TopComb.simplyConnectedSpace_euclideanSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_euclideanSphere

#check TopComb.antipodalMap_homotopic
/-- info: 'TopComb.antipodalMap_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalMap_homotopic

#check TopComb.coe_sphereTwoReflection_apply
/-- info: 'TopComb.coe_sphereTwoReflection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sphereTwoReflection_apply

#check TopComb.sphereTwoReflection_comp_self
/-- info: 'TopComb.sphereTwoReflection_comp_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereTwoReflection_comp_self

#check TopComb.sphereTwoReflection_northPole
/-- info: 'TopComb.sphereTwoReflection_northPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereTwoReflection_northPole

#check TopComb.not_homotopic_sphereTwoReflection_id
/-- info: 'TopComb.not_homotopic_sphereTwoReflection_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_homotopic_sphereTwoReflection_id

#check TopComb.sphereTwoReflection_homotopic_neg
/-- info: 'TopComb.sphereTwoReflection_homotopic_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereTwoReflection_homotopic_neg

#check TopComb.sphereTwoDegree_sphereClass
/-- info: 'TopComb.sphereTwoDegree_sphereClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereTwoDegree_sphereClass

#check TopComb.sphereTwoDegree_antipodalMap
/-- info: 'TopComb.sphereTwoDegree_antipodalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereTwoDegree_antipodalMap

/-! ### `OverHigherDisksGram` -/

#check TopComb.exists_orthogonalGroup_mul_eq
/-- info: 'TopComb.exists_orthogonalGroup_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalGroup_mul_eq

#check TopComb.orthogonalGroup_transpose_mul
/-- info: 'TopComb.orthogonalGroup_transpose_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_transpose_mul

#check TopComb.orthogonalGroup_mul_transpose
/-- info: 'TopComb.orthogonalGroup_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_mul_transpose

#check TopComb.transpose_mul_self_smul
/-- info: 'TopComb.transpose_mul_self_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_mul_self_smul

#check TopComb.mem_orthogonalStabilizer_iff
/-- info: 'TopComb.mem_orthogonalStabilizer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orthogonalStabilizer_iff

#check TopComb.frameMatrix_apply
/-- info: 'TopComb.frameMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameMatrix_apply

#check TopComb.mul_frameMatrix_apply
/-- info: 'TopComb.mul_frameMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_frameMatrix_apply

#check TopComb.transpose_frameMatrix_mul
/-- info: 'TopComb.transpose_frameMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_frameMatrix_mul

#check TopComb.mul_frameMatrix_eq_iff
/-- info: 'TopComb.mul_frameMatrix_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_frameMatrix_eq_iff

#check TopComb.outer_apply
/-- info: 'TopComb.outer_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outer_apply

#check TopComb.dotProduct_self_eq_norm_sq
/-- info: 'TopComb.dotProduct_self_eq_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dotProduct_self_eq_norm_sq

#check TopComb.outer_mul_outer
/-- info: 'TopComb.outer_mul_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outer_mul_outer

#check TopComb.outer_neg
/-- info: 'TopComb.outer_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outer_neg

#check TopComb.transpose_outer
/-- info: 'TopComb.transpose_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_outer

#check TopComb.outer_mulVec
/-- info: 'TopComb.outer_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outer_mulVec

#check TopComb.continuous_outer
/-- info: 'TopComb.continuous_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_outer

#check TopComb.rootCoeff_mul
/-- info: 'TopComb.rootCoeff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootCoeff_mul

#check TopComb.rootCoeff_mul_norm_sq
/-- info: 'TopComb.rootCoeff_mul_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootCoeff_mul_norm_sq

#check TopComb.transpose_defectRoot
/-- info: 'TopComb.transpose_defectRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_defectRoot

#check TopComb.defectRoot_neg
/-- info: 'TopComb.defectRoot_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.defectRoot_neg

#check TopComb.defectRoot_mul_self
/-- info: 'TopComb.defectRoot_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.defectRoot_mul_self

#check TopComb.continuous_defectRoot
/-- info: 'TopComb.continuous_defectRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_defectRoot

#check TopComb.isUnit_defectRoot
/-- info: 'TopComb.isUnit_defectRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_defectRoot

#check TopComb.exists_orthogonalGroup_smul_eq_of_norm
/-- info: 'TopComb.exists_orthogonalGroup_smul_eq_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalGroup_smul_eq_of_norm

#check TopComb.mul_outer_mul_transpose
/-- info: 'TopComb.mul_outer_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_outer_mul_transpose

#check TopComb.norm_lastVector
/-- info: 'TopComb.norm_lastVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_lastVector

#check TopComb.one_sub_outer_lastVector
/-- info: 'TopComb.one_sub_outer_lastVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_outer_lastVector

#check TopComb.DefectSpace.base_mk
/-- info: 'TopComb.DefectSpace.base_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.base_mk

#check TopComb.DefectSpace.mat_mk
/-- info: 'TopComb.DefectSpace.mat_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.mat_mk

#check TopComb.DefectSpace.transpose_mat_mul
/-- info: 'TopComb.DefectSpace.transpose_mat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.transpose_mat_mul

#check TopComb.DefectSpace.ext
/-- info: 'TopComb.DefectSpace.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.ext

#check TopComb.DefectSpace.continuous_base
/-- info: 'TopComb.DefectSpace.continuous_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.continuous_base

#check TopComb.DefectSpace.continuous_mat
/-- info: 'TopComb.DefectSpace.continuous_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.continuous_mat

#check TopComb.DefectSpace.continuous_mk
/-- info: 'TopComb.DefectSpace.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.continuous_mk

#check TopComb.DefectSpace.isClosed_setOf
/-- info: 'TopComb.DefectSpace.isClosed_setOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.isClosed_setOf

#check TopComb.DefectSpace.abs_mat_le
/-- info: 'TopComb.DefectSpace.abs_mat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.abs_mat_le

#check TopComb.DefectSpace.base_smul
/-- info: 'TopComb.DefectSpace.base_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.base_smul

#check TopComb.DefectSpace.mat_smul
/-- info: 'TopComb.DefectSpace.mat_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.mat_smul

#check TopComb.DefectSpace.exists_smul_eq
/-- info: 'TopComb.DefectSpace.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.exists_smul_eq

#check TopComb.DefectSpace.transpose_frame_mul_defectRoot_mul
/-- info: 'TopComb.DefectSpace.transpose_frame_mul_defectRoot_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.transpose_frame_mul_defectRoot_mul

#check TopComb.DefectSpace.base_sect
/-- info: 'TopComb.DefectSpace.base_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.base_sect

#check TopComb.DefectSpace.mat_sect
/-- info: 'TopComb.DefectSpace.mat_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.mat_sect

#check TopComb.DefectSpace.orbitTypeOf_eq_of_isUnit
/-- info: 'TopComb.DefectSpace.orbitTypeOf_eq_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.orbitTypeOf_eq_of_isUnit

#check TopComb.DefectSpace.orbitTypeOf_of_norm_eq
/-- info: 'TopComb.DefectSpace.orbitTypeOf_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.orbitTypeOf_of_norm_eq

#check TopComb.DefectSpace.orbitTypeOf_of_norm_lt
/-- info: 'TopComb.DefectSpace.orbitTypeOf_of_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectSpace.orbitTypeOf_of_norm_lt

#check TopComb.defectSpaceOver_proj
/-- info: 'TopComb.defectSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.defectSpaceOver_proj

#check TopComb.defectSpace_equivalent_of_homotopy
/-- info: 'TopComb.defectSpace_equivalent_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.defectSpace_equivalent_of_homotopy

/-! ### `OverHigherDisksCone` -/

#check TopComb.sphereDirection_smul
/-- info: 'TopComb.sphereDirection_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDirection_smul

#check TopComb.sphereDirection_of_norm_eq_one
/-- info: 'TopComb.sphereDirection_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDirection_of_norm_eq_one

#check TopComb.coneFun_of_eq_zero
/-- info: 'TopComb.coneFun_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneFun_of_eq_zero

#check TopComb.coneFun_of_ne_zero
/-- info: 'TopComb.coneFun_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneFun_of_ne_zero

#check TopComb.norm_coneFun
/-- info: 'TopComb.norm_coneFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_coneFun

#check TopComb.continuous_coneFun
/-- info: 'TopComb.continuous_coneFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coneFun

#check TopComb.norm_sphereConeMap
/-- info: 'TopComb.norm_sphereConeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sphereConeMap

#check TopComb.norm_sphereConeMap_le
/-- info: 'TopComb.norm_sphereConeMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sphereConeMap_le

#check TopComb.sphereConeMap_of_eq_zero
/-- info: 'TopComb.sphereConeMap_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeMap_of_eq_zero

#check TopComb.sphereConeMap_of_ne_zero
/-- info: 'TopComb.sphereConeMap_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeMap_of_ne_zero

#check TopComb.coe_polar
/-- info: 'TopComb.coe_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_polar

#check TopComb.norm_polar
/-- info: 'TopComb.norm_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_polar

#check TopComb.continuous_polar
/-- info: 'TopComb.continuous_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_polar

#check TopComb.sphereConeMap_polar
/-- info: 'TopComb.sphereConeMap_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeMap_polar

#check TopComb.sphereConeMap_of_norm_eq_one
/-- info: 'TopComb.sphereConeMap_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeMap_of_norm_eq_one

#check TopComb.sphereConeMap_antipodalMap
/-- info: 'TopComb.sphereConeMap_antipodalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeMap_antipodalMap

#check TopComb.diskStructure_of_norm_eq
/-- info: 'TopComb.diskStructure_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskStructure_of_norm_eq

#check TopComb.diskStructure_of_norm_ne
/-- info: 'TopComb.diskStructure_of_norm_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskStructure_of_norm_ne

#check TopComb.coneSpaceOver_proj
/-- info: 'TopComb.coneSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSpaceOver_proj

#check TopComb.coneSpaceOver_equivalent_of_homotopic
/-- info: 'TopComb.coneSpaceOver_equivalent_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSpaceOver_equivalent_of_homotopic

#check TopComb.coneSpaceOver_equivalent_antipodalMap
/-- info: 'TopComb.coneSpaceOver_equivalent_antipodalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSpaceOver_equivalent_antipodalMap

/-! ### `OverHigherDisksInvariant` -/

#check TopComb.homotopic_of_inner_pos
/-- info: 'TopComb.homotopic_of_inner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_inner_pos

#check TopComb.continuous_orthogonalGroup_smul
/-- info: 'TopComb.continuous_orthogonalGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalGroup_smul

#check TopComb.orthogonalGroup_smul_mem_sphere
/-- info: 'TopComb.orthogonalGroup_smul_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_smul_mem_sphere

#check TopComb.coe_rotateMap
/-- info: 'TopComb.coe_rotateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_rotateMap

#check TopComb.rotateMap_homotopic
/-- info: 'TopComb.rotateMap_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotateMap_homotopic

#check TopComb.orthogonalGroup_det
/-- info: 'TopComb.orthogonalGroup_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalGroup_det

#check TopComb.rotateMap_const_homotopic
/-- info: 'TopComb.rotateMap_const_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rotateMap_const_homotopic

#check TopComb.transpose_frame_mul_frame
/-- info: 'TopComb.transpose_frame_mul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_frame_mul_frame

#check TopComb.frameMatrix_mul_transpose
/-- info: 'TopComb.frameMatrix_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameMatrix_mul_transpose

#check TopComb.frameSign_mem
/-- info: 'TopComb.frameSign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameSign_mem

#check TopComb.one_add_frameSign
/-- info: 'TopComb.one_add_frameSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_add_frameSign

#check TopComb.frame_mul_transpose_mul_eq
/-- info: 'TopComb.frame_mul_transpose_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_mul_transpose_mul_eq

#check TopComb.frameSign_mul_frame
/-- info: 'TopComb.frameSign_mul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameSign_mul_frame

#check TopComb.frameReflection_mul
/-- info: 'TopComb.frameReflection_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameReflection_mul

#check TopComb.trace_outer_mul_outer
/-- info: 'TopComb.trace_outer_mul_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_outer_mul_outer

#check TopComb.trace_outer
/-- info: 'TopComb.trace_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_outer

#check TopComb.continuous_sectMatrix
/-- info: 'TopComb.continuous_sectMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sectMatrix

#check TopComb.frame_mul_sectMatrix
/-- info: 'TopComb.frame_mul_sectMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_mul_sectMatrix

#check TopComb.transpose_sectMatrix_mul
/-- info: 'TopComb.transpose_sectMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_sectMatrix_mul

#check TopComb.outer_mul_sectMatrix
/-- info: 'TopComb.outer_mul_sectMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outer_mul_sectMatrix

#check TopComb.isUnit_det_defectRoot_sphereConeMap
/-- info: 'TopComb.isUnit_det_defectRoot_sphereConeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_det_defectRoot_sphereConeMap

#check TopComb.transitionMatrix_mul
/-- info: 'TopComb.transitionMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transitionMatrix_mul

#check TopComb.transitionMatrix_mem
/-- info: 'TopComb.transitionMatrix_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transitionMatrix_mem

#check TopComb.continuousOn_transitionMatrix
/-- info: 'TopComb.continuousOn_transitionMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_transitionMatrix

#check TopComb.inner_transitionMatrix
/-- info: 'TopComb.inner_transitionMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_transitionMatrix

#check TopComb.homotopic_or_of_equivariantHomeomorph
/-- info: 'TopComb.homotopic_or_of_equivariantHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_or_of_equivariantHomeomorph

#check TopComb.homotopic_or_of_coneSpaceOver_equivalent
/-- info: 'TopComb.homotopic_or_of_coneSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_or_of_coneSpaceOver_equivalent

#check TopComb.coneSpaceOver_equivalent_iff
/-- info: 'TopComb.coneSpaceOver_equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSpaceOver_equivalent_iff

/-! ### `OverHigherDisksFrames` -/

#check TopComb.exists_map_coset_of_contractible
/-- info: 'TopComb.exists_map_coset_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_coset_of_contractible

#check TopComb.frame_mul_one_sub_outer
/-- info: 'TopComb.frame_mul_one_sub_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_mul_one_sub_outer

#check TopComb.isClosed_orthogonalStabilizer
/-- info: 'TopComb.isClosed_orthogonalStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_orthogonalStabilizer

#check TopComb.orthogonalStabilizer_antitone
/-- info: 'TopComb.orthogonalStabilizer_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalStabilizer_antitone

#check TopComb.cosetFrame_mk
/-- info: 'TopComb.cosetFrame_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFrame_mk

#check TopComb.cosetFrame_smul
/-- info: 'TopComb.cosetFrame_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFrame_smul

#check TopComb.frame_mul_transpose_mul_eq_of_forall
/-- info: 'TopComb.frame_mul_transpose_mul_eq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_mul_transpose_mul_eq_of_forall

#check TopComb.mul_mul_frame_of_mem_normalizer
/-- info: 'TopComb.mul_mul_frame_of_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_mul_frame_of_mem_normalizer

#check TopComb.mul_frame_eq
/-- info: 'TopComb.mul_frame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_frame_eq

#check TopComb.transpose_compressFrame_mul
/-- info: 'TopComb.transpose_compressFrame_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_compressFrame_mul

#check TopComb.compressFrame_inv
/-- info: 'TopComb.compressFrame_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressFrame_inv

#check TopComb.compressFrame_mul_outer
/-- info: 'TopComb.compressFrame_mul_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressFrame_mul_outer

#check TopComb.defectRoot_smul_mul
/-- info: 'TopComb.defectRoot_smul_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.defectRoot_smul_mul

#check TopComb.defectRoot_congr
/-- info: 'TopComb.defectRoot_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.defectRoot_congr

#check TopComb.extendFrame_mul_frame
/-- info: 'TopComb.extendFrame_mul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendFrame_mul_frame

#check TopComb.continuous_extendFrame
/-- info: 'TopComb.continuous_extendFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_extendFrame

#check TopComb.isPreconnected_fixedPointsNormalizer_frame
/-- info: 'TopComb.isPreconnected_fixedPointsNormalizer_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_fixedPointsNormalizer_frame

#check TopComb.continuous_collarRadius
/-- info: 'TopComb.continuous_collarRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_collarRadius

#check TopComb.continuous_unitRadius
/-- info: 'TopComb.continuous_unitRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_unitRadius

#check TopComb.diskCollar_onI
/-- info: 'TopComb.diskCollar_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCollar_onI

#check TopComb.diskStructure_diskCollar_zero
/-- info: 'TopComb.diskStructure_diskCollar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskStructure_diskCollar_zero

#check TopComb.diskStructure_of_ne
/-- info: 'TopComb.diskStructure_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskStructure_of_ne

#check TopComb.diskCollar_mem_regular_iff
/-- info: 'TopComb.diskCollar_mem_regular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskCollar_mem_regular_iff

/-! ### `OverHigherDisksExhaust` -/

#check TopComb.orthogonalStabilizer_succ_le
/-- info: 'TopComb.orthogonalStabilizer_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalStabilizer_succ_le

#check TopComb.coe_cylinderRadius_one
/-- info: 'TopComb.coe_cylinderRadius_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_cylinderRadius_one

#check TopComb.norm_radius_smul_lastVector_le
/-- info: 'TopComb.norm_radius_smul_lastVector_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_radius_smul_lastVector_le

#check TopComb.defectRoot_lastVector
/-- info: 'TopComb.defectRoot_lastVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.defectRoot_lastVector

#check TopComb.cylinderFrame_mkCyl
/-- info: 'TopComb.cylinderFrame_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderFrame_mkCyl

#check TopComb.exists_eq_mkCyl
/-- info: 'TopComb.exists_eq_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_mkCyl

#check TopComb.compressFrame_mul_defectRoot
/-- info: 'TopComb.compressFrame_mul_defectRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressFrame_mul_defectRoot

#check TopComb.inv_smul_lastVector_mem
/-- info: 'TopComb.inv_smul_lastVector_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_smul_lastVector_mem

#check TopComb.coe_poleMap
/-- info: 'TopComb.coe_poleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_poleMap

#check TopComb.eq_or_eq_neg_of_outer_eq
/-- info: 'TopComb.eq_or_eq_neg_of_outer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_or_eq_neg_of_outer_eq

#check TopComb.poleMap_smul
/-- info: 'TopComb.poleMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleMap_smul

#check TopComb.locallyPathConnectedSpace_euclideanSphere
/-- info: 'TopComb.locallyPathConnectedSpace_euclideanSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyPathConnectedSpace_euclideanSphere

#check TopComb.exists_sphereMap
/-- info: 'TopComb.exists_sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereMap

#check TopComb.collarFrame_mk
/-- info: 'TopComb.collarFrame_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarFrame_mk

#check TopComb.connectedSpace_euclideanSphere
/-- info: 'TopComb.connectedSpace_euclideanSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_euclideanSphere

#check TopComb.isProper_diskCollar
/-- info: 'TopComb.isProper_diskCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProper_diskCollar

#check TopComb.transpose_cosetFrame_mul
/-- info: 'TopComb.transpose_cosetFrame_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_cosetFrame_mul

#check TopComb.exists_coneSpaceOver_equivalent
/-- info: 'TopComb.exists_coneSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coneSpaceOver_equivalent

/-! ### `OverHigherDisksClasses` -/

#check TopComb.coneClass_eq_iff
/-- info: 'TopComb.coneClass_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneClass_eq_iff

#check TopComb.mk_eq_coneClass_iff
/-- info: 'TopComb.mk_eq_coneClass_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_eq_coneClass_iff

#check TopComb.coneClass_surjective
/-- info: 'TopComb.coneClass_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneClass_surjective

#check TopComb.mapClassesToOrthogonalDisk_mk
/-- info: 'TopComb.mapClassesToOrthogonalDisk_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapClassesToOrthogonalDisk_mk

#check TopComb.bijective_mapClassesToOrthogonalDisk
/-- info: 'TopComb.bijective_mapClassesToOrthogonalDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_mapClassesToOrthogonalDisk

#check TopComb.homotopyGroupEquivOrthogonalDiskClasses_apply
/-- info: 'TopComb.homotopyGroupEquivOrthogonalDiskClasses_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroupEquivOrthogonalDiskClasses_apply

#check TopComb.coneSpaceOver_equivalent_iff_absDegree
/-- info: 'TopComb.coneSpaceOver_equivalent_iff_absDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSpaceOver_equivalent_iff_absDegree

#check TopComb.orthogonalDiskClassesEquivNat_coneClass
/-- info: 'TopComb.orthogonalDiskClassesEquivNat_coneClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalDiskClassesEquivNat_coneClass

/-! ### `OverHigherDisksTwisted` -/

#check TopComb.shiftMatrix_apply
/-- info: 'TopComb.shiftMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftMatrix_apply

#check TopComb.mul_shiftMatrix_apply
/-- info: 'TopComb.mul_shiftMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_shiftMatrix_apply

#check TopComb.transpose_shiftMatrix_mul
/-- info: 'TopComb.transpose_shiftMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_shiftMatrix_mul

#check TopComb.transpose_frame_mul_frame_self
/-- info: 'TopComb.transpose_frame_mul_frame_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_frame_mul_frame_self

#check TopComb.transpose_frame_mul_shiftMatrix
/-- info: 'TopComb.transpose_frame_mul_shiftMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_frame_mul_shiftMatrix

#check TopComb.transpose_shiftMatrix_mul_frame
/-- info: 'TopComb.transpose_shiftMatrix_mul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_shiftMatrix_mul_frame

#check TopComb.frame_mul_transpose_add
/-- info: 'TopComb.frame_mul_transpose_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frame_mul_transpose_add

#check TopComb.stabilizer_mul_frame
/-- info: 'TopComb.stabilizer_mul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_mul_frame

#check TopComb.transpose_frame_mul_stabilizer
/-- info: 'TopComb.transpose_frame_mul_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_frame_mul_stabilizer

#check TopComb.stabilizer_mul_shiftMatrix
/-- info: 'TopComb.stabilizer_mul_shiftMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_mul_shiftMatrix

#check TopComb.lowerBlock_mem
/-- info: 'TopComb.lowerBlock_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerBlock_mem

#check TopComb.blockSum_mul_frame
/-- info: 'TopComb.blockSum_mul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSum_mul_frame

#check TopComb.blockSum_mul_shiftMatrix
/-- info: 'TopComb.blockSum_mul_shiftMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSum_mul_shiftMatrix

#check TopComb.blockSum_mem
/-- info: 'TopComb.blockSum_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSum_mem

#check TopComb.mul_shiftMatrix_eq
/-- info: 'TopComb.mul_shiftMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_shiftMatrix_eq

#check TopComb.continuous_orthogonalStabilizerEquiv
/-- info: 'TopComb.continuous_orthogonalStabilizerEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalStabilizerEquiv

#check TopComb.blockFrame_mul_frame
/-- info: 'TopComb.blockFrame_mul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockFrame_mul_frame

#check TopComb.blockFrame_mul_shiftMatrix
/-- info: 'TopComb.blockFrame_mul_shiftMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockFrame_mul_shiftMatrix

#check TopComb.eq_of_mul_frame_of_mul_shiftMatrix
/-- info: 'TopComb.eq_of_mul_frame_of_mul_shiftMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_mul_frame_of_mul_shiftMatrix

#check TopComb.transpose_blockFrame_mul
/-- info: 'TopComb.transpose_blockFrame_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transpose_blockFrame_mul

#check TopComb.mul_blockFrame
/-- info: 'TopComb.mul_blockFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_blockFrame

#check TopComb.exists_twistedProduct_defectSpace
/-- info: 'TopComb.exists_twistedProduct_defectSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_twistedProduct_defectSpace

#check TopComb.outer_shiftVector
/-- info: 'TopComb.outer_shiftVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outer_shiftVector

#check TopComb.norm_shiftVector
/-- info: 'TopComb.norm_shiftVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_shiftVector

#check TopComb.shiftVector_smul
/-- info: 'TopComb.shiftVector_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftVector_smul

#check TopComb.continuous_shiftVector
/-- info: 'TopComb.continuous_shiftVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_shiftVector

#check TopComb.shiftVector_mem_sphere
/-- info: 'TopComb.shiftVector_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftVector_mem_sphere

#check TopComb.sphereConeMap_shiftSphereMap
/-- info: 'TopComb.sphereConeMap_shiftSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConeMap_shiftSphereMap

#check TopComb.inner_shiftVector_single
/-- info: 'TopComb.inner_shiftVector_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_shiftVector_single

#check TopComb.homotopic_of_inner_eq_zero
/-- info: 'TopComb.homotopic_of_inner_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_inner_eq_zero

#check TopComb.shiftSphereMap_homotopic
/-- info: 'TopComb.shiftSphereMap_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftSphereMap_homotopic

#check TopComb.BlockSphere.smul_fst
/-- info: 'TopComb.BlockSphere.smul_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockSphere.smul_fst

#check TopComb.BlockSphere.smul_snd
/-- info: 'TopComb.BlockSphere.smul_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockSphere.smul_snd

#check TopComb.outer_fin_one
/-- info: 'TopComb.outer_fin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outer_fin_one

#check TopComb.exists_blockSphere_homeomorph
/-- info: 'TopComb.exists_blockSphere_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_blockSphere_homeomorph

#check TopComb.exists_twistedProduct_homeomorph_of_equivalent
/-- info: 'TopComb.exists_twistedProduct_homeomorph_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_twistedProduct_homeomorph_of_equivalent

#check TopComb.exists_twistedProduct_homeomorph_sphere
/-- info: 'TopComb.exists_twistedProduct_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_twistedProduct_homeomorph_sphere

/-! ### `OverHigherDisksUnitary` -/

#check TopComb.genLoopMul_apply
/-- info: 'TopComb.genLoopMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.genLoopMul_apply

#check TopComb.homotopyGroup_mk_mul
/-- info: 'TopComb.homotopyGroup_mk_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroup_mk_mul

#check TopComb.homotopyGroup_mk_zpow
/-- info: 'TopComb.homotopyGroup_mk_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroup_mk_zpow

#check TopComb.continuous_pauli
/-- info: 'TopComb.continuous_pauli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_pauli

#check TopComb.conjTranspose_pauli
/-- info: 'TopComb.conjTranspose_pauli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_pauli

#check TopComb.norm_sq_fin_three
/-- info: 'TopComb.norm_sq_fin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_fin_three

#check TopComb.pauli_mul_self
/-- info: 'TopComb.pauli_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pauli_mul_self

#check TopComb.pauli_smul
/-- info: 'TopComb.pauli_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pauli_smul

#check TopComb.spinMatrix_eq
/-- info: 'TopComb.spinMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinMatrix_eq

#check TopComb.continuous_spinMatrix
/-- info: 'TopComb.continuous_spinMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_spinMatrix

#check TopComb.spinMatrix_mem
/-- info: 'TopComb.spinMatrix_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinMatrix_mem

#check TopComb.specialUnitaryGroup_entries
/-- info: 'TopComb.specialUnitaryGroup_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialUnitaryGroup_entries

#check TopComb.exists_spinMatrix_eq
/-- info: 'TopComb.exists_spinMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_spinMatrix_eq

#check TopComb.spinMatrix_injective
/-- info: 'TopComb.spinMatrix_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spinMatrix_injective

#check TopComb.continuous_frontVector
/-- info: 'TopComb.continuous_frontVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_frontVector

#check TopComb.sq_add_norm_frontVector
/-- info: 'TopComb.sq_add_norm_frontVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_add_norm_frontVector

#check TopComb.spherePoint_mem
/-- info: 'TopComb.spherePoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePoint_mem

#check TopComb.frontVector_spherePoint
/-- info: 'TopComb.frontVector_spherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frontVector_spherePoint

#check TopComb.spherePoint_apply_three
/-- info: 'TopComb.spherePoint_apply_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePoint_apply_three

#check TopComb.coe_sphereSU
/-- info: 'TopComb.coe_sphereSU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sphereSU

#check TopComb.bijective_sphereSU
/-- info: 'TopComb.bijective_sphereSU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sphereSU

#check TopComb.simplyConnectedSpace_specialUnitaryGroup_two
/-- info: 'TopComb.simplyConnectedSpace_specialUnitaryGroup_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_specialUnitaryGroup_two

#check TopComb.sphereSU_northPole
/-- info: 'TopComb.sphereSU_northPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSU_northPole

#check TopComb.toSphere_genLoopZpow_cubeSU
/-- info: 'TopComb.toSphere_genLoopZpow_cubeSU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSphere_genLoopZpow_cubeSU

#check TopComb.toSphere_cubeSU
/-- info: 'TopComb.toSphere_cubeSU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSphere_cubeSU

#check TopComb.bijective_zmultiplesHom_cubeSU
/-- info: 'TopComb.bijective_zmultiplesHom_cubeSU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_zmultiplesHom_cubeSU

#check TopComb.exists_homotopic_sphereSU_zpow
/-- info: 'TopComb.exists_homotopic_sphereSU_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopic_sphereSU_zpow

#check TopComb.sinc_mul_self
/-- info: 'TopComb.sinc_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sinc_mul_self

#check TopComb.expPauli_eq
/-- info: 'TopComb.expPauli_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expPauli_eq

#check TopComb.cos_sq_add_norm_sq
/-- info: 'TopComb.cos_sq_add_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cos_sq_add_norm_sq

#check TopComb.expPauli_mem
/-- info: 'TopComb.expPauli_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expPauli_mem

#check TopComb.expPauli_zero
/-- info: 'TopComb.expPauli_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expPauli_zero

#check TopComb.expPauli_add
/-- info: 'TopComb.expPauli_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expPauli_add

#check TopComb.continuous_expPauli
/-- info: 'TopComb.continuous_expPauli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_expPauli

#check TopComb.coe_ballPinch
/-- info: 'TopComb.coe_ballPinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_ballPinch

#check TopComb.sphereSU_ballPinch
/-- info: 'TopComb.sphereSU_ballPinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSU_ballPinch

#check TopComb.ballPinch_of_norm_eq_one
/-- info: 'TopComb.ballPinch_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballPinch_of_norm_eq_one

#check TopComb.frontVector_ballPinch
/-- info: 'TopComb.frontVector_ballPinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frontVector_ballPinch

#check TopComb.surjective_ballPinch
/-- info: 'TopComb.surjective_ballPinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_ballPinch

#check TopComb.ballPinch_eq_iff
/-- info: 'TopComb.ballPinch_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballPinch_eq_iff

#check TopComb.exists_homotopy_ballSU_zpow
/-- info: 'TopComb.exists_homotopy_ballSU_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_ballSU_zpow

#check TopComb.coe_sphereSU_ballPinch_zpow
/-- info: 'TopComb.coe_sphereSU_ballPinch_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sphereSU_ballPinch_zpow

/-! ### `OverHigherDisksDiagonal` -/

#check TopComb.exists_unitaryGroup_mulVec_eq
/-- info: 'TopComb.exists_unitaryGroup_mulVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitaryGroup_mulVec_eq

#check TopComb.exists_unitaryGroup_mul_eq
/-- info: 'TopComb.exists_unitaryGroup_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitaryGroup_mul_eq

#check TopComb.unitaryGroup_conjTranspose_mul
/-- info: 'TopComb.unitaryGroup_conjTranspose_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryGroup_conjTranspose_mul

#check TopComb.unitaryGroup_mul_conjTranspose
/-- info: 'TopComb.unitaryGroup_mul_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryGroup_mul_conjTranspose

#check TopComb.conjTranspose_mul_self_smul
/-- info: 'TopComb.conjTranspose_mul_self_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_mul_self_smul

#check TopComb.density_apply_zero_zero
/-- info: 'TopComb.density_apply_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.density_apply_zero_zero

#check TopComb.density_apply_one_one
/-- info: 'TopComb.density_apply_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.density_apply_one_one

#check TopComb.density_apply_zero_one
/-- info: 'TopComb.density_apply_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.density_apply_zero_one

#check TopComb.density_apply_one_zero
/-- info: 'TopComb.density_apply_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.density_apply_one_zero

#check TopComb.density_injective
/-- info: 'TopComb.density_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.density_injective

#check TopComb.trace_density
/-- info: 'TopComb.trace_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_density

#check TopComb.det_density
/-- info: 'TopComb.det_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_density

#check TopComb.conjTranspose_density
/-- info: 'TopComb.conjTranspose_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_density

#check TopComb.continuous_density
/-- info: 'TopComb.continuous_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_density

#check TopComb.rootTrace_sq
/-- info: 'TopComb.rootTrace_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootTrace_sq

#check TopComb.rootTrace_pos
/-- info: 'TopComb.rootTrace_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootTrace_pos

#check TopComb.continuous_rootTrace
/-- info: 'TopComb.continuous_rootTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rootTrace

#check TopComb.continuous_densityRoot
/-- info: 'TopComb.continuous_densityRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_densityRoot

#check TopComb.conjTranspose_densityRoot
/-- info: 'TopComb.conjTranspose_densityRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_densityRoot

#check TopComb.add_pauli_mul
/-- info: 'TopComb.add_pauli_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_pauli_mul

#check TopComb.densityRoot_mul_self
/-- info: 'TopComb.densityRoot_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.densityRoot_mul_self

#check TopComb.densityRoot_of_norm_eq_one
/-- info: 'TopComb.densityRoot_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.densityRoot_of_norm_eq_one

#check TopComb.det_densityRoot
/-- info: 'TopComb.det_densityRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_densityRoot

#check TopComb.DiagonalSphere.trace_eq
/-- info: 'TopComb.DiagonalSphere.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.trace_eq

#check TopComb.DiagonalSphere.mem_iff
/-- info: 'TopComb.DiagonalSphere.mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.mem_iff

#check TopComb.DiagonalSphere.coe_smul
/-- info: 'TopComb.DiagonalSphere.coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.coe_smul

#check TopComb.DiagonalSphere.continuous_bloch
/-- info: 'TopComb.DiagonalSphere.continuous_bloch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.continuous_bloch

#check TopComb.DiagonalSphere.density_bloch
/-- info: 'TopComb.DiagonalSphere.density_bloch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.density_bloch

#check TopComb.DiagonalSphere.gram_eq
/-- info: 'TopComb.DiagonalSphere.gram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.gram_eq

#check TopComb.DiagonalSphere.norm_bloch_le
/-- info: 'TopComb.DiagonalSphere.norm_bloch_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.norm_bloch_le

#check TopComb.DiagonalSphere.density_base
/-- info: 'TopComb.DiagonalSphere.density_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.density_base

#check TopComb.DiagonalSphere.base_eq_iff
/-- info: 'TopComb.DiagonalSphere.base_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.base_eq_iff

#check TopComb.DiagonalSphere.continuous_base
/-- info: 'TopComb.DiagonalSphere.continuous_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.continuous_base

#check TopComb.DiagonalSphere.base_smul
/-- info: 'TopComb.DiagonalSphere.base_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.base_smul

#check TopComb.DiagonalSphere.exists_smul_eq
/-- info: 'TopComb.DiagonalSphere.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.exists_smul_eq

#check TopComb.DiagonalSphere.conjTranspose_twoFrame_mul
/-- info: 'TopComb.DiagonalSphere.conjTranspose_twoFrame_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.conjTranspose_twoFrame_mul

#check TopComb.DiagonalSphere.conjTranspose_twoFrame_mul_mul
/-- info: 'TopComb.DiagonalSphere.conjTranspose_twoFrame_mul_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.conjTranspose_twoFrame_mul_mul

#check TopComb.DiagonalSphere.coe_ofFrame
/-- info: 'TopComb.DiagonalSphere.coe_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.coe_ofFrame

#check TopComb.DiagonalSphere.conjTranspose_densityRoot_mul
/-- info: 'TopComb.DiagonalSphere.conjTranspose_densityRoot_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.conjTranspose_densityRoot_mul

#check TopComb.DiagonalSphere.coe_sect
/-- info: 'TopComb.DiagonalSphere.coe_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.coe_sect

#check TopComb.DiagonalSphere.base_sect
/-- info: 'TopComb.DiagonalSphere.base_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.base_sect

#check TopComb.DiagonalSphere.exists_eq_smul_sect
/-- info: 'TopComb.DiagonalSphere.exists_eq_smul_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalSphere.exists_eq_smul_sect

#check TopComb.diagonalSpaceOver_proj
/-- info: 'TopComb.diagonalSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalSpaceOver_proj

/-! ### `OverHigherDisksFrameMaps` -/

#check TopComb.density_mul_self
/-- info: 'TopComb.density_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.density_mul_self

#check TopComb.isUnit_det_densityRoot
/-- info: 'TopComb.isUnit_det_densityRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_det_densityRoot

#check TopComb.isFrameAt_densityRoot
/-- info: 'TopComb.isFrameAt_densityRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFrameAt_densityRoot

#check TopComb.IsFrameAt.exists_factor
/-- info: 'TopComb.IsFrameAt.exists_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFrameAt.exists_factor

#check TopComb.existsUnique_frameImage
/-- info: 'TopComb.existsUnique_frameImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_frameImage

#check TopComb.exists_frameHomotopy
/-- info: 'TopComb.exists_frameHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_frameHomotopy

#check TopComb.frameHomotopy_eq
/-- info: 'TopComb.frameHomotopy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameHomotopy_eq

#check TopComb.frameHomotopy_spec
/-- info: 'TopComb.frameHomotopy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameHomotopy_spec

#check TopComb.frameHomotopy_smul
/-- info: 'TopComb.frameHomotopy_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameHomotopy_smul

#check TopComb.frameHomotopy_sect
/-- info: 'TopComb.frameHomotopy_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameHomotopy_sect

#check TopComb.isSelfEquivalence_diagonal_iff
/-- info: 'TopComb.isSelfEquivalence_diagonal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSelfEquivalence_diagonal_iff

#check TopComb.eq_of_sect_eq
/-- info: 'TopComb.eq_of_sect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_sect_eq

#check TopComb.exists_unitary_reflection
/-- info: 'TopComb.exists_unitary_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitary_reflection

#check TopComb.mul_mul_eq_trace_smul
/-- info: 'TopComb.mul_mul_eq_trace_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_mul_eq_trace_smul

#check TopComb.exists_frameMap
/-- info: 'TopComb.exists_frameMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_frameMap

#check TopComb.homotopicWith_of_frameMap
/-- info: 'TopComb.homotopicWith_of_frameMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicWith_of_frameMap

/-! ### `OverHigherDisksFramePaths` -/

#check TopComb.homotopicWith_isFrameMap
/-- info: 'TopComb.homotopicWith_isFrameMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicWith_isFrameMap

#check TopComb.isFrameMap_right
/-- info: 'TopComb.isFrameMap_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFrameMap_right

#check TopComb.densityRootMap_apply
/-- info: 'TopComb.densityRootMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.densityRootMap_apply

#check TopComb.isFrameMap_densityRootMap
/-- info: 'TopComb.isFrameMap_densityRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFrameMap_densityRootMap

#check TopComb.IsFrameAt.smul
/-- info: 'TopComb.IsFrameAt.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFrameAt.smul

#check TopComb.norm_exp_ofReal_mul_I'
/-- info: 'TopComb.norm_exp_ofReal_mul_I'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_exp_ofReal_mul_I'

#check TopComb.exists_frameMap_eq_on_sphere
/-- info: 'TopComb.exists_frameMap_eq_on_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_frameMap_eq_on_sphere

#check TopComb.commute_density
/-- info: 'TopComb.commute_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commute_density

#check TopComb.continuous_radialCap
/-- info: 'TopComb.continuous_radialCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_radialCap

#check TopComb.continuous_phaseRotation
/-- info: 'TopComb.continuous_phaseRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_phaseRotation

#check TopComb.phaseRotation_zero
/-- info: 'TopComb.phaseRotation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phaseRotation_zero

#check TopComb.conjTranspose_expPauli_mul
/-- info: 'TopComb.conjTranspose_expPauli_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_expPauli_mul

#check TopComb.det_expPauli
/-- info: 'TopComb.det_expPauli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_expPauli

#check TopComb.conjTranspose_smul_expPauli_mul
/-- info: 'TopComb.conjTranspose_smul_expPauli_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_smul_expPauli_mul

#check TopComb.phaseRotation_commute
/-- info: 'TopComb.phaseRotation_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phaseRotation_commute

#check TopComb.det_phaseRotation
/-- info: 'TopComb.det_phaseRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_phaseRotation

#check TopComb.phaseRotation_eq
/-- info: 'TopComb.phaseRotation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phaseRotation_eq

#check TopComb.density_mul_density_neg
/-- info: 'TopComb.density_mul_density_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.density_mul_density_neg

#check TopComb.isOpen_openBall
/-- info: 'TopComb.isOpen_openBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_openBall

#check TopComb.norm_eq_one_of_notMem_openBall
/-- info: 'TopComb.norm_eq_one_of_notMem_openBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_eq_one_of_notMem_openBall

#check TopComb.exists_phase
/-- info: 'TopComb.exists_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_phase

#check TopComb.exists_rotatedFrame
/-- info: 'TopComb.exists_rotatedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rotatedFrame

#check TopComb.exists_frameMap_det_eq
/-- info: 'TopComb.exists_frameMap_det_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_frameMap_det_eq

#check TopComb.continuous_quaternionPart
/-- info: 'TopComb.continuous_quaternionPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quaternionPart

#check TopComb.quaternionPart_mul
/-- info: 'TopComb.quaternionPart_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quaternionPart_mul

#check TopComb.quaternionPart_densityRoot
/-- info: 'TopComb.quaternionPart_densityRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quaternionPart_densityRoot

#check TopComb.exists_eq_mul_densityRoot
/-- info: 'TopComb.exists_eq_mul_densityRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_mul_densityRoot

#check TopComb.isFrameAt_expPauli_mul
/-- info: 'TopComb.isFrameAt_expPauli_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFrameAt_expPauli_mul

#check TopComb.expFrameHomotopy_apply
/-- info: 'TopComb.expFrameHomotopy_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expFrameHomotopy_apply

#check TopComb.expFrameHomotopy_zero
/-- info: 'TopComb.expFrameHomotopy_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expFrameHomotopy_zero

#check TopComb.expFrameHomotopy_one
/-- info: 'TopComb.expFrameHomotopy_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expFrameHomotopy_one

#check TopComb.homotopicWith_densityRootMap
/-- info: 'TopComb.homotopicWith_densityRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicWith_densityRootMap

#check TopComb.homotopicWith_id_diagonal
/-- info: 'TopComb.homotopicWith_id_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicWith_id_diagonal

#check TopComb.subsingleton_selfEquivalenceClasses_diagonal
/-- info: 'TopComb.subsingleton_selfEquivalenceClasses_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_selfEquivalenceClasses_diagonal

/-! ### `OverHigherDisksPairs` -/

#check TopComb.mem_diagonalTorus_iff
/-- info: 'TopComb.mem_diagonalTorus_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_diagonalTorus_iff

#check TopComb.coe_specialToUnitary
/-- info: 'TopComb.coe_specialToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_specialToUnitary

#check TopComb.continuous_specialToUnitary
/-- info: 'TopComb.continuous_specialToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_specialToUnitary

#check TopComb.continuous_circle_coe
/-- info: 'TopComb.continuous_circle_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circle_coe

#check TopComb.circle_mul_star
/-- info: 'TopComb.circle_mul_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_mul_star

#check TopComb.coe_torusMatrix
/-- info: 'TopComb.coe_torusMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_torusMatrix

#check TopComb.continuous_torusMatrix
/-- info: 'TopComb.continuous_torusMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_torusMatrix

#check TopComb.torusMatrix_mem
/-- info: 'TopComb.torusMatrix_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusMatrix_mem

#check TopComb.torusMatrix_mul
/-- info: 'TopComb.torusMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusMatrix_mul

#check TopComb.torusMatrix_one
/-- info: 'TopComb.torusMatrix_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusMatrix_one

#check TopComb.det_torusMatrix
/-- info: 'TopComb.det_torusMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_torusMatrix

#check TopComb.norm_det_unitary
/-- info: 'TopComb.norm_det_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_det_unitary

#check TopComb.coe_unitaryDet
/-- info: 'TopComb.coe_unitaryDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_unitaryDet

#check TopComb.unitaryDet_specialToUnitary
/-- info: 'TopComb.unitaryDet_specialToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryDet_specialToUnitary

#check TopComb.unitaryDet_torusMatrix_mul
/-- info: 'TopComb.unitaryDet_torusMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryDet_torusMatrix_mul

#check TopComb.specialToUnitary_unitaryRetraction
/-- info: 'TopComb.specialToUnitary_unitaryRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialToUnitary_unitaryRetraction

#check TopComb.unitaryRetraction_specialToUnitary
/-- info: 'TopComb.unitaryRetraction_specialToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryRetraction_specialToUnitary

#check TopComb.bijective_map_specialToUnitary
/-- info: 'TopComb.bijective_map_specialToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_map_specialToUnitary

#check TopComb.bijective_unitaryGenerator_zpow
/-- info: 'TopComb.bijective_unitaryGenerator_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_unitaryGenerator_zpow

#check TopComb.homotopyGroupUnitaryTwoEquiv_ofAdd
/-- info: 'TopComb.homotopyGroupUnitaryTwoEquiv_ofAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroupUnitaryTwoEquiv_ofAdd

#check TopComb.norm_sphereToBall
/-- info: 'TopComb.norm_sphereToBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sphereToBall

#check TopComb.exists_sphereToBall_eq
/-- info: 'TopComb.exists_sphereToBall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereToBall_eq

#check TopComb.isClosedEmbedding_sphereToBall
/-- info: 'TopComb.isClosedEmbedding_sphereToBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_sphereToBall

#check TopComb.exists_circle_lift
/-- info: 'TopComb.exists_circle_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_lift

#check TopComb.exists_torusMatrix_eq
/-- info: 'TopComb.exists_torusMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_torusMatrix_eq

#check TopComb.continuous_expTorus
/-- info: 'TopComb.continuous_expTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_expTorus

#check TopComb.expTorus_mem
/-- info: 'TopComb.expTorus_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expTorus_mem

#check TopComb.expTorus_zero
/-- info: 'TopComb.expTorus_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expTorus_zero

#check TopComb.expTorus_mul_neg
/-- info: 'TopComb.expTorus_mul_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expTorus_mul_neg

#check TopComb.exists_expTorus_eq
/-- info: 'TopComb.exists_expTorus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_expTorus_eq

#check TopComb.ballPower_apply
/-- info: 'TopComb.ballPower_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballPower_apply

#check TopComb.ballPower_of_norm_eq_one
/-- info: 'TopComb.ballPower_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballPower_of_norm_eq_one

#check TopComb.ballPair_homotopic
/-- info: 'TopComb.ballPair_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballPair_homotopic

#check TopComb.exists_homotopic_ballPower
/-- info: 'TopComb.exists_homotopic_ballPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopic_ballPower

#check TopComb.exists_phase_extension
/-- info: 'TopComb.exists_phase_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_phase_extension

#check TopComb.eq_of_homotopic_ballPower
/-- info: 'TopComb.eq_of_homotopic_ballPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_homotopic_ballPower

#check TopComb.bijective_ballPowerClass
/-- info: 'TopComb.bijective_ballPowerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_ballPowerClass

#check TopComb.pairClassesUnitaryEquiv_zpow
/-- info: 'TopComb.pairClassesUnitaryEquiv_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairClassesUnitaryEquiv_zpow

/-! ### `OverHigherDisksNormalizer` -/

#check TopComb.isFiniteDimRealLieGroup_unitaryGroup_fin
/-- info: 'TopComb.isFiniteDimRealLieGroup_unitaryGroup_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_unitaryGroup_fin

#check TopComb.firstProjection_mul_self
/-- info: 'TopComb.firstProjection_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstProjection_mul_self

#check TopComb.conjTranspose_firstProjection
/-- info: 'TopComb.conjTranspose_firstProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_firstProjection

#check TopComb.mem_frameStabilizer
/-- info: 'TopComb.mem_frameStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_frameStabilizer

#check TopComb.isClosed_frameStabilizer
/-- info: 'TopComb.isClosed_frameStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_frameStabilizer

#check TopComb.eq_of_fixed_frameStabilizer
/-- info: 'TopComb.eq_of_fixed_frameStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_fixed_frameStabilizer

#check TopComb.inv_mul_mul_cancel
/-- info: 'TopComb.inv_mul_mul_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_mul_mul_cancel

#check TopComb.mul_conjTranspose_eq_of_corner
/-- info: 'TopComb.mul_conjTranspose_eq_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_conjTranspose_eq_of_corner

#check TopComb.mem_normalizer_frameStabilizer_iff
/-- info: 'TopComb.mem_normalizer_frameStabilizer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_frameStabilizer_iff

#check TopComb.mem_pairStabilizer
/-- info: 'TopComb.mem_pairStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pairStabilizer

#check TopComb.pairStabilizer_le
/-- info: 'TopComb.pairStabilizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairStabilizer_le

#check TopComb.isClosed_pairStabilizer
/-- info: 'TopComb.isClosed_pairStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_pairStabilizer

#check TopComb.isClosed_lineStabilizer
/-- info: 'TopComb.isClosed_lineStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_lineStabilizer

#check TopComb.mul_twoFrame_of_mem_normalizer
/-- info: 'TopComb.mul_twoFrame_of_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_twoFrame_of_mem_normalizer

#check TopComb.coe_normalizerToUnitary
/-- info: 'TopComb.coe_normalizerToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_normalizerToUnitary

#check TopComb.twoFrame_mul_normalizerToUnitary
/-- info: 'TopComb.twoFrame_mul_normalizerToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoFrame_mul_normalizerToUnitary

#check TopComb.continuous_normalizerToUnitary
/-- info: 'TopComb.continuous_normalizerToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_normalizerToUnitary

#check TopComb.normalizerToUnitary_eq_one_iff
/-- info: 'TopComb.normalizerToUnitary_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerToUnitary_eq_one_iff

#check TopComb.surjective_normalizerToUnitary
/-- info: 'TopComb.surjective_normalizerToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_normalizerToUnitary

#check TopComb.normalizerQuotientToUnitary_mk
/-- info: 'TopComb.normalizerQuotientToUnitary_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotientToUnitary_mk

#check TopComb.bijective_normalizerQuotientToUnitary
/-- info: 'TopComb.bijective_normalizerQuotientToUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_normalizerQuotientToUnitary

#check TopComb.isClosed_normalizer_pairStabilizer
/-- info: 'TopComb.isClosed_normalizer_pairStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_normalizer_pairStabilizer

#check TopComb.normalizerUnitaryEquiv_mk
/-- info: 'TopComb.normalizerUnitaryEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerUnitaryEquiv_mk

#check TopComb.mem_diagonalTorus_of_apply_one_zero
/-- info: 'TopComb.mem_diagonalTorus_of_apply_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_diagonalTorus_of_apply_one_zero

#check TopComb.commute_firstProjection
/-- info: 'TopComb.commute_firstProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commute_firstProjection

#check TopComb.mem_normalizer_lineStabilizer_iff
/-- info: 'TopComb.mem_normalizer_lineStabilizer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_lineStabilizer_iff

#check TopComb.normalizerUnitaryEquiv_mem_diagonalTorus_iff
/-- info: 'TopComb.normalizerUnitaryEquiv_mem_diagonalTorus_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerUnitaryEquiv_mem_diagonalTorus_iff

#check TopComb.exists_density_eq_conj
/-- info: 'TopComb.exists_density_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_density_eq_conj

#check TopComb.mem_stabilizer_iff_mul
/-- info: 'TopComb.mem_stabilizer_iff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_stabilizer_iff_mul

#check TopComb.diagonalStructure_of_norm_lt
/-- info: 'TopComb.diagonalStructure_of_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalStructure_of_norm_lt

#check TopComb.diagonalStructure_of_norm_eq_one
/-- info: 'TopComb.diagonalStructure_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalStructure_of_norm_eq_one

#check TopComb.mem_regular_diskCollar_iff
/-- info: 'TopComb.mem_regular_diskCollar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_regular_diskCollar_iff

#check TopComb.coe_regularDiskHomeomorph
/-- info: 'TopComb.coe_regularDiskHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_regularDiskHomeomorph

#check TopComb.regularDiskHomeomorph_mem_iff
/-- info: 'TopComb.regularDiskHomeomorph_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularDiskHomeomorph_mem_iff

#check TopComb.pairMapComp_homotopic
/-- info: 'TopComb.pairMapComp_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairMapComp_homotopic

#check TopComb.exists_homotopyGroup_equiv_of_pairs
/-- info: 'TopComb.exists_homotopyGroup_equiv_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyGroup_equiv_of_pairs

#check TopComb.nonempty_homotopyGroup_equiv_selfEquivalenceClasses
/-- info: 'TopComb.nonempty_homotopyGroup_equiv_selfEquivalenceClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyGroup_equiv_selfEquivalenceClasses

/-! ### `OverHigherDisksTrivial` -/

#check TopComb.hasEquivariantCharts_productRegular
/-- info: 'TopComb.hasEquivariantCharts_productRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_productRegular

#check TopComb.coe_productReduction_homeomorph
/-- info: 'TopComb.coe_productReduction_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_productReduction_homeomorph

#check TopComb.isReduction_productReduction
/-- info: 'TopComb.isReduction_productReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isReduction_productReduction

#check TopComb.one_mem_range_productReduction
/-- info: 'TopComb.one_mem_range_productReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_mem_range_productReduction

#check TopComb.diagonalStructure_diskCollar_zero
/-- info: 'TopComb.diagonalStructure_diskCollar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalStructure_diskCollar_zero

#check TopComb.diagonalStructure_of_ne
/-- info: 'TopComb.diagonalStructure_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalStructure_of_ne

#check TopComb.t2Space_normalizerQuotient_pairStabilizer
/-- info: 'TopComb.t2Space_normalizerQuotient_pairStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_normalizerQuotient_pairStabilizer

#check TopComb.t2Space_trivialDiskSpace
/-- info: 'TopComb.t2Space_trivialDiskSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_trivialDiskSpace

#check TopComb.continuousSMul_trivialDiskSpace
/-- info: 'TopComb.continuousSMul_trivialDiskSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_trivialDiskSpace

#check TopComb.nonempty_selfEquivalenceClasses_trivialDiskSpaceOver
/-- info: 'TopComb.nonempty_selfEquivalenceClasses_trivialDiskSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_selfEquivalenceClasses_trivialDiskSpaceOver
