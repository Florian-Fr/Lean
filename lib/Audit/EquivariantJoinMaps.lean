module

import TopComb.TransformationGroups.EquivariantJoinMapsFixedDimension
import TopComb.TransformationGroups.EquivariantJoinMapsFiniteHomotopy

/-! # Axiom audit of the library: joining maps between fixed points

Prints the statements on two fixed points `x` and `y` of an action of a cyclic group or of the
circle group which are joined by an equivariant map of the suspension of a free sphere, and on the
representations `Θ_x` and `Θ_y` on the tangent spaces, and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/EquivariantJoinMaps.lean`.

The results are used for Theorems VI.10.2 and VI.10.3, Corollary VI.10.4 and the first halves of
Corollaries VI.11.4, VI.11.5 and of Theorem VI.11.8 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (pp. 355-366). -/

/-! ### `EquivariantJoinMapsBasic` -/

#check TopComb.CSphere
/-- info: 'TopComb.CSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSphere

#check TopComb.CDisk
/-- info: 'TopComb.CDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CDisk

#check TopComb.UnitC
/-- info: 'TopComb.UnitC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitC

#check TopComb.sphereToDisk
/-- info: 'TopComb.sphereToDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereToDisk

#check TopComb.coe_sphereToDisk
/-- info: 'TopComb.coe_sphereToDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sphereToDisk

#check TopComb.sphereToDisk_smul
/-- info: 'TopComb.sphereToDisk_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereToDisk_smul

#check TopComb.exists_sphereToDisk
/-- info: 'TopComb.exists_sphereToDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereToDisk

#check TopComb.norm_smul_disk
/-- info: 'TopComb.norm_smul_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_smul_disk

#check TopComb.smul_smul_disk
/-- info: 'TopComb.smul_smul_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_smul_disk

#check TopComb.smul_smul_sphere
/-- info: 'TopComb.smul_smul_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_smul_sphere

#check TopComb.JoinedOverSphere
/-- info: 'TopComb.JoinedOverSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverSphere

#check TopComb.JoinedOverDisk
/-- info: 'TopComb.JoinedOverDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverDisk

#check TopComb.isEmpty_cSphere_zero
/-- info: 'TopComb.isEmpty_cSphere_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_cSphere_zero

#check TopComb.JoinedOverDisk.of_path
/-- info: 'TopComb.JoinedOverDisk.of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverDisk.of_path

#check TopComb.CylinderBoundary
/-- info: 'TopComb.CylinderBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderBoundary

#check TopComb.cylinderTime
/-- info: 'TopComb.cylinderTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTime

#check TopComb.continuous_cylinderTime
/-- info: 'TopComb.continuous_cylinderTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cylinderTime

#check TopComb.cylinderTime_neg_one
/-- info: 'TopComb.cylinderTime_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTime_neg_one

#check TopComb.cylinderTime_one
/-- info: 'TopComb.cylinderTime_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTime_one

#check TopComb.cylinderTime_two_mul_sub_one
/-- info: 'TopComb.cylinderTime_two_mul_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTime_two_mul_sub_one

#check TopComb.cylinderBoundaryFun
/-- info: 'TopComb.cylinderBoundaryFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderBoundaryFun

#check TopComb.cylinderBoundaryFun_of_norm
/-- info: 'TopComb.cylinderBoundaryFun_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderBoundaryFun_of_norm

#check TopComb.cylinderBoundaryFun_top
/-- info: 'TopComb.cylinderBoundaryFun_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderBoundaryFun_top

#check TopComb.cylinderBoundaryFun_bottom
/-- info: 'TopComb.cylinderBoundaryFun_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderBoundaryFun_bottom

#check TopComb.cylinderBoundary_cases
/-- info: 'TopComb.cylinderBoundary_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderBoundary_cases

#check TopComb.boundaryMap
/-- info: 'TopComb.boundaryMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryMap

#check TopComb.boundaryMap_apply
/-- info: 'TopComb.boundaryMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryMap_apply

#check TopComb.exists_extension_of_nullhomotopic
/-- info: 'TopComb.exists_extension_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_nullhomotopic

#check TopComb.finrank_cylinder
/-- info: 'TopComb.finrank_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_cylinder

#check TopComb.nullhomotopic_boundaryMap
/-- info: 'TopComb.nullhomotopic_boundaryMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_boundaryMap

#check TopComb.JoinedOverSphere.joinedOverDisk
/-- info: 'TopComb.JoinedOverSphere.joinedOverDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverSphere.joinedOverDisk

#check TopComb.norm_toLp_cons
/-- info: 'TopComb.norm_toLp_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_toLp_cons

#check TopComb.continuous_toLp_cons
/-- info: 'TopComb.continuous_toLp_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_toLp_cons

#check TopComb.coheight
/-- info: 'TopComb.coheight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coheight

#check TopComb.coheight_sq
/-- info: 'TopComb.coheight_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coheight_sq

#check TopComb.coheight_nonneg
/-- info: 'TopComb.coheight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coheight_nonneg

#check TopComb.coheight_eq_zero_iff
/-- info: 'TopComb.coheight_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coheight_eq_zero_iff

#check TopComb.coheight_smul
/-- info: 'TopComb.coheight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coheight_smul

#check TopComb.continuous_coheight
/-- info: 'TopComb.continuous_coheight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coheight

#check TopComb.diskJoinMap
/-- info: 'TopComb.diskJoinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskJoinMap

#check TopComb.diskJoinMap_zero
/-- info: 'TopComb.diskJoinMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskJoinMap_zero

#check TopComb.diskJoinMap_succ
/-- info: 'TopComb.diskJoinMap_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskJoinMap_succ

#check TopComb.diskJoinMap_ext
/-- info: 'TopComb.diskJoinMap_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskJoinMap_ext

#check TopComb.diskJoinMap_smul
/-- info: 'TopComb.diskJoinMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskJoinMap_smul

#check TopComb.diskJoinMap_eq_iff
/-- info: 'TopComb.diskJoinMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskJoinMap_eq_iff

#check TopComb.diskJoinMap_surjective
/-- info: 'TopComb.diskJoinMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskJoinMap_surjective

#check TopComb.exists_descend_diskJoin
/-- info: 'TopComb.exists_descend_diskJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_descend_diskJoin

/-! ### `EquivariantJoinMapsCircle` -/

#check TopComb.JoinedOverDisk.joinedOverSphere
/-- info: 'TopComb.JoinedOverDisk.joinedOverSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverDisk.joinedOverSphere

#check TopComb.joinedOverSphere_of_subsingleton
/-- info: 'TopComb.joinedOverSphere_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinedOverSphere_of_subsingleton

/-! ### `EquivariantJoinMapsPower` -/

#check TopComb.prodMapL2
/-- info: 'TopComb.prodMapL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodMapL2

#check TopComb.norm_prodMapL2
/-- info: 'TopComb.norm_prodMapL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_prodMapL2

#check TopComb.assocIsometry
/-- info: 'TopComb.assocIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.assocIsometry

#check TopComb.sphereDegree_sphereRestrict_prod_real
/-- info: 'TopComb.sphereDegree_sphereRestrict_prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_sphereRestrict_prod_real

#check TopComb.nullhomotopic_comp_sphereDegreeMap
/-- info: 'TopComb.nullhomotopic_comp_sphereDegreeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_comp_sphereDegreeMap

#check TopComb.nullhomotopic_comp_of_pow_eq_one
/-- info: 'TopComb.nullhomotopic_comp_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_comp_of_pow_eq_one

#check TopComb.cylinderPowFun
/-- info: 'TopComb.cylinderPowFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPowFun

#check TopComb.norm_cylinderPowFun
/-- info: 'TopComb.norm_cylinderPowFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_cylinderPowFun

#check TopComb.cylinderPow
/-- info: 'TopComb.cylinderPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderPow

#check TopComb.cylinderEquivL2
/-- info: 'TopComb.cylinderEquivL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderEquivL2

#check TopComb.sphereDegree_cylinderPow
/-- info: 'TopComb.sphereDegree_cylinderPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_cylinderPow

#check TopComb.spherePow_smul
/-- info: 'TopComb.spherePow_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePow_smul

#check TopComb.JoinedOverSphere.exists_joinedOverDisk_pow
/-- info: 'TopComb.JoinedOverSphere.exists_joinedOverDisk_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverSphere.exists_joinedOverDisk_pow

/-! ### `EquivariantJoinMapsCircleFinite` -/

#check TopComb.exists_pow_eq_one_of_finite
/-- info: 'TopComb.exists_pow_eq_one_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_eq_one_of_finite

#check TopComb.exists_joinedOverSphere_pow_of_finite
/-- info: 'TopComb.exists_joinedOverSphere_pow_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_joinedOverSphere_pow_of_finite

/-! ### `EquivariantJoinMapsNull` -/

#check TopComb.NullOutside
/-- info: 'TopComb.NullOutside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NullOutside

#check TopComb.NullHomotopic
/-- info: 'TopComb.NullHomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NullHomotopic

#check TopComb.NullHomotopic.symm
/-- info: 'TopComb.NullHomotopic.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NullHomotopic.symm

#check TopComb.NullHomotopic.trans
/-- info: 'TopComb.NullHomotopic.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NullHomotopic.trans

#check TopComb.nullHomotopic_comp
/-- info: 'TopComb.nullHomotopic_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullHomotopic_comp

#check TopComb.NullOutside.nullHomotopic_scale
/-- info: 'TopComb.NullOutside.nullHomotopic_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NullOutside.nullHomotopic_scale

#check TopComb.CubeCoord
/-- info: 'TopComb.CubeCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord

#check TopComb.cubeToBall
/-- info: 'TopComb.cubeToBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeToBall

#check TopComb.ballToCube
/-- info: 'TopComb.ballToCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballToCube

#check TopComb.cubeToBall_ballToCube
/-- info: 'TopComb.cubeToBall_ballToCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeToBall_ballToCube

#check TopComb.ballToCube_cubeToBall
/-- info: 'TopComb.ballToCube_cubeToBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballToCube_cubeToBall

#check TopComb.one_le_norm_cubeToBall
/-- info: 'TopComb.one_le_norm_cubeToBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_le_norm_cubeToBall

#check TopComb.exists_one_le_abs
/-- info: 'TopComb.exists_one_le_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_one_le_abs

#check TopComb.ballToCube_mem_boundary
/-- info: 'TopComb.ballToCube_mem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballToCube_mem_boundary

#check TopComb.nullLoop
/-- info: 'TopComb.nullLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullLoop

#check TopComb.nullLoop_apply
/-- info: 'TopComb.nullLoop_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullLoop_apply

#check TopComb.nullLoop_homotopic_iff
/-- info: 'TopComb.nullLoop_homotopic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullLoop_homotopic_iff

#check TopComb.exists_nullLoop_eq
/-- info: 'TopComb.exists_nullLoop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nullLoop_eq

#check TopComb.symmAt_nullLoop
/-- info: 'TopComb.symmAt_nullLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.symmAt_nullLoop

#check TopComb.nullLoop_union
/-- info: 'TopComb.nullLoop_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullLoop_union

#check TopComb.CubeCoord.transport
/-- info: 'TopComb.CubeCoord.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.transport

#check TopComb.CubeCoord.one_le_norm_symm
/-- info: 'TopComb.CubeCoord.one_le_norm_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.one_le_norm_symm

#check TopComb.CubeCoord.nullOutside_transport
/-- info: 'TopComb.CubeCoord.nullOutside_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.nullOutside_transport

#check TopComb.CubeCoord.cls
/-- info: 'TopComb.CubeCoord.cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.cls

#check TopComb.CubeCoord.exists_norm_le
/-- info: 'TopComb.CubeCoord.exists_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.exists_norm_le

#check TopComb.CubeCoord.cls_eq_iff
/-- info: 'TopComb.CubeCoord.cls_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.cls_eq_iff

#check TopComb.CubeCoord.cls_eq_of_nullHomotopic
/-- info: 'TopComb.CubeCoord.cls_eq_of_nullHomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.cls_eq_of_nullHomotopic

#check TopComb.CubeCoord.exists_cls_eq
/-- info: 'TopComb.CubeCoord.exists_cls_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.exists_cls_eq

#check TopComb.CubeCoord.cls_const
/-- info: 'TopComb.CubeCoord.cls_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.cls_const

#check TopComb.CubeCoord.cls_union
/-- info: 'TopComb.CubeCoord.cls_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.cls_union

#check TopComb.CubeCoord.cls_reflect
/-- info: 'TopComb.CubeCoord.cls_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.cls_reflect

#check TopComb.CubeCoord.mapHom_cls
/-- info: 'TopComb.CubeCoord.mapHom_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeCoord.mapHom_cls

/-! ### `EquivariantJoinMapsBall` -/

#check TopComb.exists_concat_slices
/-- info: 'TopComb.exists_concat_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_concat_slices

#check TopComb.exists_ball_extension
/-- info: 'TopComb.exists_ball_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ball_extension

#check TopComb.ballRetraction
/-- info: 'TopComb.ballRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballRetraction

#check TopComb.coe_ballRetraction
/-- info: 'TopComb.coe_ballRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_ballRetraction

#check TopComb.ballRetraction_of_norm_le
/-- info: 'TopComb.ballRetraction_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballRetraction_of_norm_le

#check TopComb.ballRetraction_coe
/-- info: 'TopComb.ballRetraction_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballRetraction_coe

#check TopComb.norm_ballRetraction
/-- info: 'TopComb.norm_ballRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_ballRetraction

#check TopComb.bottomMap
/-- info: 'TopComb.bottomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottomMap

#check TopComb.bottomMap_apply
/-- info: 'TopComb.bottomMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottomMap_apply

#check TopComb.bottomMap_coe
/-- info: 'TopComb.bottomMap_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottomMap_coe

#check TopComb.nullOutside_bottomMap
/-- info: 'TopComb.nullOutside_bottomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullOutside_bottomMap

#check TopComb.nullHomotopic_bottomMap
/-- info: 'TopComb.nullHomotopic_bottomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullHomotopic_bottomMap

#check TopComb.complexCoord
/-- info: 'TopComb.complexCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexCoord

#check TopComb.complexCoord_re
/-- info: 'TopComb.complexCoord_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexCoord_re

#check TopComb.complexCoord_im
/-- info: 'TopComb.complexCoord_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexCoord_im

#check TopComb.complexRealCoord
/-- info: 'TopComb.complexRealCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexRealCoord

#check TopComb.complexRealCoord_zero
/-- info: 'TopComb.complexRealCoord_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexRealCoord_zero

#check TopComb.complexRealCoord_symm_update
/-- info: 'TopComb.complexRealCoord_symm_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexRealCoord_symm_update

#check TopComb.complexRealCoord_symm_snd
/-- info: 'TopComb.complexRealCoord_symm_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexRealCoord_symm_snd

#check TopComb.smulHom
/-- info: 'TopComb.smulHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulHom

#check TopComb.smulHom_mul
/-- info: 'TopComb.smulHom_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulHom_mul

#check TopComb.smulHom_one
/-- info: 'TopComb.smulHom_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulHom_one

#check TopComb.smulMonoidHom
/-- info: 'TopComb.smulMonoidHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulMonoidHom

#check TopComb.unitPath
/-- info: 'TopComb.unitPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitPath

#check TopComb.unitPath_zero
/-- info: 'TopComb.unitPath_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitPath_zero

#check TopComb.unitPath_one
/-- info: 'TopComb.unitPath_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitPath_one

#check TopComb.NullOutside.nullHomotopic_rotate
/-- info: 'TopComb.NullOutside.nullHomotopic_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NullOutside.nullHomotopic_rotate

#check TopComb.NullOutside.nullHomotopic_rotate_fst
/-- info: 'TopComb.NullOutside.nullHomotopic_rotate_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NullOutside.nullHomotopic_rotate_fst

/-! ### `EquivariantJoinMapsBumps` -/

#check TopComb.exists_small_support
/-- info: 'TopComb.exists_small_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_small_support

#check TopComb.exists_equivariant_norm
/-- info: 'TopComb.exists_equivariant_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_norm

/-! ### `EquivariantJoinMapsNorm` -/

#check TopComb.coe_smul_disk
/-- info: 'TopComb.coe_smul_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_smul_disk

#check TopComb.JoinedOverSphere.joinedOverDisk_of_norm
/-- info: 'TopComb.JoinedOverSphere.joinedOverDisk_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverSphere.joinedOverDisk_of_norm

/-! ### `EquivariantJoinMapsDifference` -/

#check TopComb.DiskCylinder
/-- info: 'TopComb.DiskCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskCylinder

#check TopComb.cylinderFst
/-- info: 'TopComb.cylinderFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderFst

#check TopComb.coe_cylinderFst
/-- info: 'TopComb.coe_cylinderFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_cylinderFst

#check TopComb.abs_cylinderSnd_le
/-- info: 'TopComb.abs_cylinderSnd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.abs_cylinderSnd_le

#check TopComb.norm_cylinderFst_le
/-- info: 'TopComb.norm_cylinderFst_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_cylinderFst_le

#check TopComb.cylinder_cases
/-- info: 'TopComb.cylinder_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinder_cases

#check TopComb.Connects
/-- info: 'TopComb.Connects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Connects

#check TopComb.SameSides
/-- info: 'TopComb.SameSides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSides

#check TopComb.CylinderSides
/-- info: 'TopComb.CylinderSides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderSides

#check TopComb.exists_connects
/-- info: 'TopComb.exists_connects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_connects

#check TopComb.Connects.nullOutside
/-- info: 'TopComb.Connects.nullOutside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Connects.nullOutside

#check TopComb.Connects.cls_eq
/-- info: 'TopComb.Connects.cls_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Connects.cls_eq

#check TopComb.bottomMap_mk
/-- info: 'TopComb.bottomMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottomMap_mk

#check TopComb.Connects.cls_mul
/-- info: 'TopComb.Connects.cls_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Connects.cls_mul

#check TopComb.gTwist
/-- info: 'TopComb.gTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gTwist

#check TopComb.gTwist_apply
/-- info: 'TopComb.gTwist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gTwist_apply

#check TopComb.gTwist_one
/-- info: 'TopComb.gTwist_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gTwist_one

#check TopComb.gTwist_mul
/-- info: 'TopComb.gTwist_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gTwist_mul

#check TopComb.sameSides_gTwist
/-- info: 'TopComb.sameSides_gTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSides_gTwist

#check TopComb.Connects.smul
/-- info: 'TopComb.Connects.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Connects.smul

#check TopComb.cyclicProd
/-- info: 'TopComb.cyclicProd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicProd

#check TopComb.Connects.cls_eq_cyclicProd
/-- info: 'TopComb.Connects.cls_eq_cyclicProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Connects.cls_eq_cyclicProd

/-! ### `EquivariantJoinMapsGluing` -/

#check TopComb.arcPoint
/-- info: 'TopComb.arcPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcPoint

#check TopComb.continuous_arcPoint
/-- info: 'TopComb.continuous_arcPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_arcPoint

#check TopComb.coe_arcPoint
/-- info: 'TopComb.coe_arcPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_arcPoint

#check TopComb.coe_arcPoint_one
/-- info: 'TopComb.coe_arcPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_arcPoint_one

#check TopComb.arcPoint_pow
/-- info: 'TopComb.arcPoint_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcPoint_pow

#check TopComb.SliceCondition
/-- info: 'TopComb.SliceCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SliceCondition

#check TopComb.joinedOverSphere_of_sliceCondition
/-- info: 'TopComb.joinedOverSphere_of_sliceCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinedOverSphere_of_sliceCondition

/-! ### `EquivariantJoinMapsCyclic` -/

#check TopComb.norm_coe_smul
/-- info: 'TopComb.norm_coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_coe_smul

#check TopComb.exists_fold
/-- info: 'TopComb.exists_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fold

#check TopComb.sliceCondition_of_null
/-- info: 'TopComb.sliceCondition_of_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceCondition_of_null

#check TopComb.Connects.sliceCondition
/-- info: 'TopComb.Connects.sliceCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Connects.sliceCondition

#check TopComb.JoinedOverDisk.joinedOverSphere_of_coboundary
/-- info: 'TopComb.JoinedOverDisk.joinedOverSphere_of_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverDisk.joinedOverSphere_of_coboundary

/-! ### `EquivariantJoinMapsCohomology` -/

#check TopComb.homotopyRep
/-- info: 'TopComb.homotopyRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyRep

#check TopComb.homotopyRep_ρ
/-- info: 'TopComb.homotopyRep_ρ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyRep_ρ

#check TopComb.exists_arcPoint
/-- info: 'TopComb.exists_arcPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_arcPoint

#check TopComb.ofMul_cyclicProd
/-- info: 'TopComb.ofMul_cyclicProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofMul_cyclicProd

#check TopComb.exists_norm_eq_of_cohomology
/-- info: 'TopComb.exists_norm_eq_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_norm_eq_of_cohomology

#check TopComb.exists_sub_eq_of_cohomology
/-- info: 'TopComb.exists_sub_eq_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sub_eq_of_cohomology

#check TopComb.homotopyRep_norm
/-- info: 'TopComb.homotopyRep_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyRep_norm

#check TopComb.exists_eq_prod_of_cohomology
/-- info: 'TopComb.exists_eq_prod_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_prod_of_cohomology

#check TopComb.exists_eq_mul_inv_of_cohomology
/-- info: 'TopComb.exists_eq_mul_inv_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_mul_inv_of_cohomology

#check TopComb.joined_of_cohomology
/-- info: 'TopComb.joined_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joined_of_cohomology

#check TopComb.joinedOverDisk_of_cohomology
/-- info: 'TopComb.joinedOverDisk_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinedOverDisk_of_cohomology

#check TopComb.joinedOverSphere_of_cohomology
/-- info: 'TopComb.joinedOverSphere_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinedOverSphere_of_cohomology

/-! ### `EquivariantJoinMapsTangent` -/

#check TopComb.ComplexifiedSpace
/-- info: 'TopComb.ComplexifiedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexifiedSpace

#check TopComb.complexifiedMap
/-- info: 'TopComb.complexifiedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexifiedMap

#check TopComb.complexifiedMap_comp
/-- info: 'TopComb.complexifiedMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexifiedMap_comp

#check TopComb.continuous_complexifiedSpace_iff
/-- info: 'TopComb.continuous_complexifiedSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_complexifiedSpace_iff

#check TopComb.continuous_complexifiedMap
/-- info: 'TopComb.continuous_complexifiedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_complexifiedMap

#check TopComb.complexifiedSpace_smul
/-- info: 'TopComb.complexifiedSpace_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexifiedSpace_smul

#check TopComb.complexRep
/-- info: 'TopComb.complexRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexRep

#check TopComb.complexifiedTrivialIso
/-- info: 'TopComb.complexifiedTrivialIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexifiedTrivialIso

#check TopComb.constPullbackIso
/-- info: 'TopComb.constPullbackIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constPullbackIso

#check TopComb.tangentVectorBundle
/-- info: 'TopComb.tangentVectorBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentVectorBundle

#check TopComb.tangentVectorBundle_smul
/-- info: 'TopComb.tangentVectorBundle_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentVectorBundle_smul

#check TopComb.tangentRep
/-- info: 'TopComb.tangentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentRep

#check TopComb.tangentRepEquiv
/-- info: 'TopComb.tangentRepEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentRepEquiv

#check TopComb.tangentRepEquiv_smul
/-- info: 'TopComb.tangentRepEquiv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentRepEquiv_smul

#check TopComb.nonempty_trivial_tangentRep_iso
/-- info: 'TopComb.nonempty_trivial_tangentRep_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_trivial_tangentRep_iso

#check TopComb.pointPullback_tangentRep_eq_zero
/-- info: 'TopComb.pointPullback_tangentRep_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentRep_eq_zero

#check TopComb.pointPullback_complexRep_tangentRep_eq_zero
/-- info: 'TopComb.pointPullback_complexRep_tangentRep_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_complexRep_tangentRep_eq_zero

/-! ### `EquivariantJoinMapsSphere` -/

#check TopComb.unitCharacter
/-- info: 'TopComb.unitCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitCharacter

#check TopComb.unitCharacter_apply
/-- info: 'TopComb.unitCharacter_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitCharacter_apply

#check TopComb.continuous_unitCharacter
/-- info: 'TopComb.continuous_unitCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_unitCharacter

#check TopComb.injective_unitCharacter
/-- info: 'TopComb.injective_unitCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_unitCharacter

#check TopComb.joinedOverSphere_of_bijective
/-- info: 'TopComb.joinedOverSphere_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinedOverSphere_of_bijective

#check TopComb.tangentDifference
/-- info: 'TopComb.tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentDifference

#check TopComb.pointPullback_tangentRep_eq_zero_of_joinedOverSphere
/-- info: 'TopComb.pointPullback_tangentRep_eq_zero_of_joinedOverSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentRep_eq_zero_of_joinedOverSphere

#check TopComb.pointPullback_tangentDifference_eq_zero_of_joinedOverSphere
/-- info: 'TopComb.pointPullback_tangentDifference_eq_zero_of_joinedOverSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentDifference_eq_zero_of_joinedOverSphere

#check TopComb.pointPullback_tangentRep_eq_zero_of_bijective
/-- info: 'TopComb.pointPullback_tangentRep_eq_zero_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentRep_eq_zero_of_bijective

#check TopComb.pointPullback_tangentRep_eq_zero_of_injective
/-- info: 'TopComb.pointPullback_tangentRep_eq_zero_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentRep_eq_zero_of_injective

#check TopComb.one_sub_pow_dvd_of_bijective
/-- info: 'TopComb.one_sub_pow_dvd_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_bijective

/-! ### `EquivariantJoinMapsGysin` -/

#check TopComb.KTheory.KRel.pull_injective_of_isClosedEmbedding
/-- info: 'TopComb.KTheory.KRel.pull_injective_of_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.pull_injective_of_isClosedEmbedding

#check TopComb.KTheory.Proj.pull_discMap_thomClass
/-- info: 'TopComb.KTheory.Proj.pull_discMap_thomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.pull_discMap_thomClass

#check TopComb.KTheory.exists_eq_mul_of_pull_eq_zero
/-- info: 'TopComb.KTheory.exists_eq_mul_of_pull_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_mul_of_pull_eq_zero

/-! ### `EquivariantJoinMapsSkeleton` -/

#check TopComb.KTheory.zeroCons
/-- info: 'TopComb.KTheory.zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.zeroCons

#check TopComb.KTheory.zeroCons_smul
/-- info: 'TopComb.KTheory.zeroCons_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.zeroCons_smul

#check TopComb.KTheory.injective_zeroCons
/-- info: 'TopComb.KTheory.injective_zeroCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.injective_zeroCons

#check TopComb.KTheory.exists_zeroCons_eq
/-- info: 'TopComb.KTheory.exists_zeroCons_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_zeroCons_eq

#check TopComb.KTheory.zeroCons_zero
/-- info: 'TopComb.KTheory.zeroCons_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.zeroCons_zero

#check TopComb.KTheory.hyperplane
/-- info: 'TopComb.KTheory.hyperplane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.hyperplane

#check TopComb.KTheory.hyperplane_mk
/-- info: 'TopComb.KTheory.hyperplane_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.hyperplane_mk

#check TopComb.KTheory.injective_hyperplane
/-- info: 'TopComb.KTheory.injective_hyperplane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.injective_hyperplane

#check TopComb.KTheory.mk_mem_range_hyperplane_iff
/-- info: 'TopComb.KTheory.mk_mem_range_hyperplane_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.mk_mem_range_hyperplane_iff

#check TopComb.KTheory.pull_hyperplane_powLine
/-- info: 'TopComb.KTheory.pull_hyperplane_powLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_hyperplane_powLine

#check TopComb.KTheory.pull_hyperplane_laurentHom
/-- info: 'TopComb.KTheory.pull_hyperplane_laurentHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_hyperplane_laurentHom

#check TopComb.KTheory.surjective_pull_hyperplane
/-- info: 'TopComb.KTheory.surjective_pull_hyperplane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.surjective_pull_hyperplane

#check TopComb.KTheory.slideMax
/-- info: 'TopComb.KTheory.slideMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideMax

#check TopComb.KTheory.slideMax_pos
/-- info: 'TopComb.KTheory.slideMax_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideMax_pos

#check TopComb.KTheory.slideMax_smul
/-- info: 'TopComb.KTheory.slideMax_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideMax_smul

#check TopComb.KTheory.continuous_slideMax
/-- info: 'TopComb.KTheory.continuous_slideMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.continuous_slideMax

#check TopComb.KTheory.slideFactor
/-- info: 'TopComb.KTheory.slideFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideFactor

#check TopComb.KTheory.slideFactor_nonneg
/-- info: 'TopComb.KTheory.slideFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideFactor_nonneg

#check TopComb.KTheory.slideVec
/-- info: 'TopComb.KTheory.slideVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideVec

#check TopComb.KTheory.slideVec_ne_zero
/-- info: 'TopComb.KTheory.slideVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideVec_ne_zero

#check TopComb.KTheory.slideVec_smul
/-- info: 'TopComb.KTheory.slideVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideVec_smul

#check TopComb.KTheory.continuous_slideVec
/-- info: 'TopComb.KTheory.continuous_slideVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.continuous_slideVec

#check TopComb.KTheory.normalize_mem_sphere
/-- info: 'TopComb.KTheory.normalize_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.normalize_mem_sphere

#check TopComb.KTheory.slide
/-- info: 'TopComb.KTheory.slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slide

#check TopComb.KTheory.slide_smul
/-- info: 'TopComb.KTheory.slide_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slide_smul

#check TopComb.KTheory.slide_zero
/-- info: 'TopComb.KTheory.slide_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slide_zero

#check TopComb.KTheory.slide_apply_zero
/-- info: 'TopComb.KTheory.slide_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slide_apply_zero

#check TopComb.KTheory.slide_one_of_le
/-- info: 'TopComb.KTheory.slide_one_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slide_one_of_le

#check TopComb.KTheory.slidePhase
/-- info: 'TopComb.KTheory.slidePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slidePhase

#check TopComb.KTheory.continuous_slidePhase
/-- info: 'TopComb.KTheory.continuous_slidePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.continuous_slidePhase

#check TopComb.KTheory.norm_slidePhase
/-- info: 'TopComb.KTheory.norm_slidePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.norm_slidePhase

#check TopComb.KTheory.norm_slidePhase_le
/-- info: 'TopComb.KTheory.norm_slidePhase_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.norm_slidePhase_le

#check TopComb.KTheory.slidePhase_smul
/-- info: 'TopComb.KTheory.slidePhase_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slidePhase_smul

#check TopComb.KTheory.slideDisc
/-- info: 'TopComb.KTheory.slideDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideDisc

#check TopComb.KTheory.slideDisc_smul
/-- info: 'TopComb.KTheory.slideDisc_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideDisc_smul

#check TopComb.KTheory.slideProjective
/-- info: 'TopComb.KTheory.slideProjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideProjective

#check TopComb.KTheory.slideProjective_mk
/-- info: 'TopComb.KTheory.slideProjective_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideProjective_mk

#check TopComb.KTheory.homotopic_slideProjective
/-- info: 'TopComb.KTheory.homotopic_slideProjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.homotopic_slideProjective

#check TopComb.KTheory.slideDisc_cases
/-- info: 'TopComb.KTheory.slideDisc_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.slideDisc_cases

#check TopComb.KTheory.exists_eq_of_pull_skeleton_eq_zero
/-- info: 'TopComb.KTheory.exists_eq_of_pull_skeleton_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_of_pull_skeleton_eq_zero

/-! ### `EquivariantJoinMapsSkeletonAction` -/

#check TopComb.TopVectorBundle.Splits.pullback
/-- info: 'TopComb.TopVectorBundle.Splits.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Splits.pullback

#check TopComb.KTheory.kBundleEquiv_pull
/-- info: 'TopComb.KTheory.kBundleEquiv_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kBundleEquiv_pull

#check TopComb.pointPullback_eq_mapGroup
/-- info: 'TopComb.pointPullback_eq_mapGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_eq_mapGroup

#check TopComb.CyclicSkeleton
/-- info: 'TopComb.CyclicSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSkeleton

#check TopComb.cyclicSkeletonIncl
/-- info: 'TopComb.cyclicSkeletonIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicSkeletonIncl

#check TopComb.injective_cyclicSkeletonIncl
/-- info: 'TopComb.injective_cyclicSkeletonIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_cyclicSkeletonIncl

#check TopComb.cyclicSkeletonIncl_smul
/-- info: 'TopComb.cyclicSkeletonIncl_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicSkeletonIncl_smul

#check TopComb.JoinedOverDisk.exists_map
/-- info: 'TopComb.JoinedOverDisk.exists_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinedOverDisk.exists_map

#check TopComb.exists_eq_of_pointPullback_skeleton_eq_zero
/-- info: 'TopComb.exists_eq_of_pointPullback_skeleton_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_of_pointPullback_skeleton_eq_zero

#check TopComb.dvd_of_pointPullback_skeleton_eq_zero
/-- info: 'TopComb.dvd_of_pointPullback_skeleton_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvd_of_pointPullback_skeleton_eq_zero

#check TopComb.pointPullback_tangentRep_skeleton_eq_zero
/-- info: 'TopComb.pointPullback_tangentRep_skeleton_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentRep_skeleton_eq_zero

#check TopComb.pointPullback_tangentDifference_skeleton_eq_zero
/-- info: 'TopComb.pointPullback_tangentDifference_skeleton_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentDifference_skeleton_eq_zero

#check TopComb.traceHom_one_complexRep_tangentRep
/-- info: 'TopComb.traceHom_one_complexRep_tangentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceHom_one_complexRep_tangentRep

#check TopComb.traceHom_one_tangentDifference
/-- info: 'TopComb.traceHom_one_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceHom_one_tangentDifference

#check TopComb.one_sub_pow_dvd_of_injective
/-- info: 'TopComb.one_sub_pow_dvd_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_injective

/-! ### `EquivariantJoinMapsConjugation` -/

#check TopComb.KTheory.CyclicRepRing.liftPow
/-- info: 'TopComb.KTheory.CyclicRepRing.liftPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.liftPow

#check TopComb.KTheory.CyclicRepRing.liftPow_mk
/-- info: 'TopComb.KTheory.CyclicRepRing.liftPow_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.liftPow_mk

#check TopComb.KTheory.CyclicRepRing.liftPow_gen
/-- info: 'TopComb.KTheory.CyclicRepRing.liftPow_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.liftPow_gen

#check TopComb.KTheory.CyclicRepRing.ringHom_ext
/-- info: 'TopComb.KTheory.CyclicRepRing.ringHom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.ringHom_ext

#check TopComb.KTheory.CyclicRepRing.charEval
/-- info: 'TopComb.KTheory.CyclicRepRing.charEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.charEval

#check TopComb.KTheory.CyclicRepRing.eq_zero_of_charEval
/-- info: 'TopComb.KTheory.CyclicRepRing.eq_zero_of_charEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.eq_zero_of_charEval

#check TopComb.KTheory.CyclicRepRing.gen_pow_pred_pow
/-- info: 'TopComb.KTheory.CyclicRepRing.gen_pow_pred_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.gen_pow_pred_pow

#check TopComb.KTheory.CyclicRepRing.conj
/-- info: 'TopComb.KTheory.CyclicRepRing.conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.conj

#check TopComb.KTheory.CyclicRepRing.conj_gen
/-- info: 'TopComb.KTheory.CyclicRepRing.conj_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.conj_gen

#check TopComb.KTheory.CyclicRepRing.augmentation_conj
/-- info: 'TopComb.KTheory.CyclicRepRing.augmentation_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.augmentation_conj

#check TopComb.KTheory.CyclicRepRing.charEval_conj
/-- info: 'TopComb.KTheory.CyclicRepRing.charEval_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.charEval_conj

#check TopComb.KTheory.CyclicRepRing.conj_eq_self
/-- info: 'TopComb.KTheory.CyclicRepRing.conj_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.conj_eq_self

#check TopComb.KTheory.CyclicRepRing.neg_mul_pow_odd
/-- info: 'TopComb.KTheory.CyclicRepRing.neg_mul_pow_odd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.neg_mul_pow_odd

#check TopComb.KTheory.CyclicRepRing.one_sub_gen_sq_dvd
/-- info: 'TopComb.KTheory.CyclicRepRing.one_sub_gen_sq_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.one_sub_gen_sq_dvd

#check TopComb.KTheory.CyclicRepRing.one_sub_pow_succ_dvd
/-- info: 'TopComb.KTheory.CyclicRepRing.one_sub_pow_succ_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.one_sub_pow_succ_dvd

#check TopComb.KTheory.one_sub_T_dvd_of_eval
/-- info: 'TopComb.KTheory.one_sub_T_dvd_of_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.one_sub_T_dvd_of_eval

#check TopComb.KTheory.eval₂_one_invert
/-- info: 'TopComb.KTheory.eval₂_one_invert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eval₂_one_invert

#check TopComb.KTheory.one_sub_T_pow_succ_dvd
/-- info: 'TopComb.KTheory.one_sub_T_pow_succ_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.one_sub_T_pow_succ_dvd

#check TopComb.KTheory.substPow
/-- info: 'TopComb.KTheory.substPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.substPow

#check TopComb.KTheory.substPow_toLaurent
/-- info: 'TopComb.KTheory.substPow_toLaurent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.substPow_toLaurent

#check TopComb.KTheory.one_sub_X_pow_dvd_of_toLaurent
/-- info: 'TopComb.KTheory.one_sub_X_pow_dvd_of_toLaurent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.one_sub_X_pow_dvd_of_toLaurent

#check TopComb.KTheory.one_sub_T_pow_dvd_of_substPow
/-- info: 'TopComb.KTheory.one_sub_T_pow_dvd_of_substPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.one_sub_T_pow_dvd_of_substPow

/-! ### `EquivariantJoinMapsRefinement` -/

#check TopComb.pointFiberRep_complexRep
/-- info: 'TopComb.pointFiberRep_complexRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointFiberRep_complexRep

#check TopComb.traceHom_complexRep
/-- info: 'TopComb.traceHom_complexRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceHom_complexRep

#check TopComb.KTheory.traceHom_cyclicRepEquiv
/-- info: 'TopComb.KTheory.traceHom_cyclicRepEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.traceHom_cyclicRepEquiv

#check TopComb.KTheory.conj_eq_self_of_traceHom
/-- info: 'TopComb.KTheory.conj_eq_self_of_traceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conj_eq_self_of_traceHom

#check TopComb.star_traceHom_tangentDifference
/-- info: 'TopComb.star_traceHom_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_traceHom_tangentDifference

#check TopComb.conj_tangentDifference
/-- info: 'TopComb.conj_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_tangentDifference

#check TopComb.prime_pow_dvd_tangentDifference
/-- info: 'TopComb.prime_pow_dvd_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prime_pow_dvd_tangentDifference

#check TopComb.one_sub_pow_dvd_of_odd
/-- info: 'TopComb.one_sub_pow_dvd_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_odd

#check TopComb.prime_pow_dvd_of_odd
/-- info: 'TopComb.prime_pow_dvd_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prime_pow_dvd_of_odd

/-! ### `EquivariantJoinMapsFixedDimension` -/

#check TopComb.sum_trace_eq_card_mul_finrank
/-- info: 'TopComb.sum_trace_eq_card_mul_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_trace_eq_card_mul_finrank

#check TopComb.even_finrank_range_sub_one
/-- info: 'TopComb.even_finrank_range_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_finrank_range_sub_one

#check TopComb.even_finrank_sub_finrank_invariants
/-- info: 'TopComb.even_finrank_sub_finrank_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_finrank_sub_finrank_invariants

#check TopComb.exists_sum_traceHom_eq
/-- info: 'TopComb.exists_sum_traceHom_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sum_traceHom_eq

#check TopComb.exists_chart_fixedPoints
/-- info: 'TopComb.exists_chart_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chart_fixedPoints

#check TopComb.finrank_invariants_tangentRep
/-- info: 'TopComb.finrank_invariants_tangentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_invariants_tangentRep

#check TopComb.sum_traceHom_tangentDifference
/-- info: 'TopComb.sum_traceHom_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_traceHom_tangentDifference

#check TopComb.prime_pow_dvd_finrank_sub
/-- info: 'TopComb.prime_pow_dvd_finrank_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prime_pow_dvd_finrank_sub

#check TopComb.two_mul_prime_pow_dvd_finrank_sub
/-- info: 'TopComb.two_mul_prime_pow_dvd_finrank_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_prime_pow_dvd_finrank_sub

/-! ### `EquivariantJoinMapsFiniteHomotopy` -/

#check TopComb.KTheory.eval₂_substPow
/-- info: 'TopComb.KTheory.eval₂_substPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eval₂_substPow

#check TopComb.KTheory.eval₂_invert_circle
/-- info: 'TopComb.KTheory.eval₂_invert_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eval₂_invert_circle

#check TopComb.KTheory.eq_of_traceHom_laurentRep
/-- info: 'TopComb.KTheory.eq_of_traceHom_laurentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_of_traceHom_laurentRep

#check TopComb.ActionThrough
/-- info: 'TopComb.ActionThrough' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ActionThrough

#check TopComb.contMDiffSMul_actionThrough
/-- info: 'TopComb.contMDiffSMul_actionThrough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_actionThrough

#check TopComb.trace_tangentRep
/-- info: 'TopComb.trace_tangentRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_tangentRep

#check TopComb.traceHom_tangentDifference
/-- info: 'TopComb.traceHom_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceHom_tangentDifference

#check TopComb.traceHom_tangentDifference_actionThrough
/-- info: 'TopComb.traceHom_tangentDifference_actionThrough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceHom_tangentDifference_actionThrough

#check TopComb.invert_tangentDifference
/-- info: 'TopComb.invert_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invert_tangentDifference

#check TopComb.one_sub_pow_dvd_of_finite_aux
/-- info: 'TopComb.one_sub_pow_dvd_of_finite_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_finite_aux

#check TopComb.one_sub_pow_dvd_of_finite
/-- info: 'TopComb.one_sub_pow_dvd_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_pow_dvd_of_finite
