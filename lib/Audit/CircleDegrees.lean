module

import TopComb.EquivariantHomotopy.RelativeHomotopySets.CofibrationDeformation
import TopComb.EquivariantHomotopy.RelativeHomotopySets.EquivalenceContraction
import TopComb.EquivariantHomotopy.RelativeHomotopySets.HomotopyLifting
import TopComb.EquivariantHomotopy.RelativeHomotopySets.InverseExtension
import TopComb.EquivariantHomotopy.RelativeHomotopySets.PointedSquares
import TopComb.TransformationGroups.CircleDegrees.Comparison
import TopComb.TransformationGroups.CircleDegrees.ComplexDegree
import TopComb.TransformationGroups.CircleDegrees.DirectSums
import TopComb.TransformationGroups.CircleDegrees.FixedDimensions
import TopComb.TransformationGroups.CircleDegrees.InvolutionDegree
import TopComb.TransformationGroups.CircleDegrees.OrientedEquivalence
import TopComb.TransformationGroups.CircleDegrees.OrthogonalJoin
import TopComb.TransformationGroups.CircleDegrees.RadialMaps
import TopComb.TransformationGroups.CircleDegrees.RepresentationDegree
import TopComb.TransformationGroups.CircleDegrees.SumDegree
import TopComb.TransformationGroups.CircleDegrees.TorusDegree
import TopComb.TransformationGroups.CircleDegrees.WeightBasis
import TopComb.TransformationGroups.CircleDegrees.WeightDegree
import TopComb.TransformationGroups.CircleDegrees.WeightModel

/-! Axiom checks for degrees of maps of representation spheres of the circle and for relative
homotopy sets. -/

#check @TopComb.IsGCofibration.exists_invariant_deformation
/--
info: 'TopComb.IsGCofibration.exists_invariant_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGCofibration.exists_invariant_deformation

#check @TopComb.nonempty_liftContraction_of_equiv
/--
info: 'TopComb.nonempty_liftContraction_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_liftContraction_of_equiv

#check @TopComb.smulPath
/--
info: 'TopComb.smulPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulPath

#check @TopComb.LiftContraction
/--
info: 'TopComb.LiftContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiftContraction

#check @TopComb.nonempty_liftContraction_of_numerable
/--
info: 'TopComb.nonempty_liftContraction_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_liftContraction_of_numerable

#check @TopComb.complementSub
/--
info: 'TopComb.complementSub' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementSub

#check @TopComb.LiftContraction.exists_extension
/--
info: 'TopComb.LiftContraction.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiftContraction.exists_extension

#check @TopComb.exists_gMap_extension_of_equiv
/--
info: 'TopComb.exists_gMap_extension_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gMap_extension_of_equiv

#check @TopComb.exists_gMap_extension_of_numerable
/--
info: 'TopComb.exists_gMap_extension_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gMap_extension_of_numerable

#check @TopComb.exists_extension_gHomotopyInverse
/--
info: 'TopComb.exists_extension_gHomotopyInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_gHomotopyInverse

#check @TopComb.cubeDiskHomeomorph
/--
info: 'TopComb.cubeDiskHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeDiskHomeomorph

#check @TopComb.cubeDiskHomeomorph_mem_boundary_iff
/--
info: 'TopComb.cubeDiskHomeomorph_mem_boundary_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeDiskHomeomorph_mem_boundary_iff

#check @TopComb.CubeDisk.corner
/--
info: 'TopComb.CubeDisk.corner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeDisk.corner

#check @TopComb.PointedSquare
/--
info: 'TopComb.PointedSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedSquare

#check @TopComb.SquareHomotopySet
/--
info: 'TopComb.SquareHomotopySet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareHomotopySet

#check @TopComb.PointedSquare.joined_iff
/--
info: 'TopComb.PointedSquare.joined_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedSquare.joined_iff

#check @TopComb.HasDiskLifting.subsingleton_squareHomotopySet
/--
info: 'TopComb.HasDiskLifting.subsingleton_squareHomotopySet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasDiskLifting.subsingleton_squareHomotopySet

#check @TopComb.hasDiskLifting_of_subsingleton_squareHomotopySet
/--
info: 'TopComb.hasDiskLifting_of_subsingleton_squareHomotopySet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_of_subsingleton_squareHomotopySet

#check @TopComb.isNConnected_of_forall_hasDiskLifting
/--
info: 'TopComb.isNConnected_of_forall_hasDiskLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_of_forall_hasDiskLifting

#check @TopComb.isNConnected_iff_subsingleton_squareHomotopySet
/--
info: 'TopComb.isNConnected_iff_subsingleton_squareHomotopySet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_iff_subsingleton_squareHomotopySet

#check @TopComb.RadialMap.card_dvd_degree_sub
/--
info: 'TopComb.RadialMap.card_dvd_degree_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.card_dvd_degree_sub

#check @TopComb.RadialMap.degree_eq_of_circle
/--
info: 'TopComb.RadialMap.degree_eq_of_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_eq_of_circle

#check @TopComb.realIsometry
/--
info: 'TopComb.realIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realIsometry

#check @TopComb.realIsometry_apply
/--
info: 'TopComb.realIsometry_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realIsometry_apply

#check @TopComb.isometryOfFinrankEq
/--
info: 'TopComb.isometryOfFinrankEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometryOfFinrankEq

#check @TopComb.RadialMap.degree_ofIsometry_complex
/--
info: 'TopComb.RadialMap.degree_ofIsometry_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_ofIsometry_complex

#check @TopComb.RadialMap.complexDegree
/--
info: 'TopComb.RadialMap.complexDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree

#check @TopComb.RadialMap.complexDegree_eq
/--
info: 'TopComb.RadialMap.complexDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_eq

#check @TopComb.RadialMap.complexDegree_of_finrank_ne
/--
info: 'TopComb.RadialMap.complexDegree_of_finrank_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_of_finrank_ne

#check @TopComb.RadialMap.complexDegree_of_subsingleton
/--
info: 'TopComb.RadialMap.complexDegree_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_of_subsingleton

#check @TopComb.RadialMap.complexDegree_comp
/--
info: 'TopComb.RadialMap.complexDegree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_comp

#check @TopComb.RadialMap.complexDegree_ofIsometry
/--
info: 'TopComb.RadialMap.complexDegree_ofIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_ofIsometry

#check @TopComb.RadialMap.complexDegree_id
/--
info: 'TopComb.RadialMap.complexDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_id

#check @TopComb.RadialMap.complexDegree_congr
/--
info: 'TopComb.RadialMap.complexDegree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_congr

#check @TopComb.RadialMap.complexDegree_eq_degree
/--
info: 'TopComb.RadialMap.complexDegree_eq_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_eq_degree

#check @TopComb.complexSphereDegree
/--
info: 'TopComb.complexSphereDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexSphereDegree

#check @TopComb.complexSphereDegree_eq_sphereDegree
/--
info: 'TopComb.complexSphereDegree_eq_sphereDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexSphereDegree_eq_sphereDegree

#check @TopComb.complexSphereDegree_eq_of_homotopic
/--
info: 'TopComb.complexSphereDegree_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexSphereDegree_eq_of_homotopic

#check @TopComb.RadialMap.degree_prod
/--
info: 'TopComb.RadialMap.degree_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_prod

#check @TopComb.RadialMap.degree_prod_of_subsingleton
/--
info: 'TopComb.RadialMap.degree_prod_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_prod_of_subsingleton

#check @TopComb.RadialMap.pow
/--
info: 'TopComb.RadialMap.pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.pow

#check @TopComb.RadialMap.pow_coe
/--
info: 'TopComb.RadialMap.pow_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.pow_coe

#check @TopComb.RadialMap.pow_mul
/--
info: 'TopComb.RadialMap.pow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.pow_mul

#check @TopComb.RadialMap.pow_eq_zero_iff
/--
info: 'TopComb.RadialMap.pow_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.pow_eq_zero_iff

#check @TopComb.RadialMap.degree_pow
/--
info: 'TopComb.RadialMap.degree_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_pow

#check @TopComb.RadialMap.pows
/--
info: 'TopComb.RadialMap.pows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.pows

#check @TopComb.RadialMap.pows_apply
/--
info: 'TopComb.RadialMap.pows_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.pows_apply

#check @TopComb.RadialMap.consIsometry
/--
info: 'TopComb.RadialMap.consIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.consIsometry

#check @TopComb.RadialMap.degree_prod_pows
/--
info: 'TopComb.RadialMap.degree_prod_pows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_prod_pows

#check @TopComb.UnitaryRep.natAbs_prod_eq_of_card_dvd
/--
info: 'TopComb.UnitaryRep.natAbs_prod_eq_of_card_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.natAbs_prod_eq_of_card_dvd

#check @TopComb.UnitaryRep.finrank_fixed_of_basis
/--
info: 'TopComb.UnitaryRep.finrank_fixed_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finrank_fixed_of_basis

#check @TopComb.UnitaryRep.finrank_fixed_eq_add
/--
info: 'TopComb.UnitaryRep.finrank_fixed_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finrank_fixed_eq_add

#check @TopComb.UnitaryRep.cyclicSubgroup
/--
info: 'TopComb.UnitaryRep.cyclicSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.cyclicSubgroup

#check @TopComb.UnitaryRep.mem_cyclicSubgroup
/--
info: 'TopComb.UnitaryRep.mem_cyclicSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.mem_cyclicSubgroup

#check @TopComb.UnitaryRep.finite_cyclicSubgroup
/--
info: 'TopComb.UnitaryRep.finite_cyclicSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finite_cyclicSubgroup

#check @TopComb.UnitaryRep.zpow_eq_one_on_cyclicSubgroup_iff
/--
info: 'TopComb.UnitaryRep.zpow_eq_one_on_cyclicSubgroup_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.zpow_eq_one_on_cyclicSubgroup_iff

#check @TopComb.UnitaryRep.IsWeightBasis.finrank_fixed_cyclicSubgroup
/--
info: 'TopComb.UnitaryRep.IsWeightBasis.finrank_fixed_cyclicSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.IsWeightBasis.finrank_fixed_cyclicSubgroup

#check @TopComb.UnitaryRep.natAbs_degree_eq_of_finrank_eq
/--
info: 'TopComb.UnitaryRep.natAbs_degree_eq_of_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.natAbs_degree_eq_of_finrank_eq

#check @TopComb.onePointInr
/--
info: 'TopComb.onePointInr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointInr

#check @TopComb.nullhomotopic_onePointInr
/--
info: 'TopComb.nullhomotopic_onePointInr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_onePointInr

#check @TopComb.sphereDegree_comp_onePointInr_eq_zero
/--
info: 'TopComb.sphereDegree_comp_onePointInr_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_comp_onePointInr_eq_zero

#check @TopComb.UnitaryRep.fixedDegree_eq_of_self
/--
info: 'TopComb.UnitaryRep.fixedDegree_eq_of_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_eq_of_self

#check @TopComb.UnitaryRep.exists_eigenbasis
/--
info: 'TopComb.UnitaryRep.exists_eigenbasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_eigenbasis

#check @TopComb.UnitaryRep.exists_eigenbasis_of_finrank_eq
/--
info: 'TopComb.UnitaryRep.exists_eigenbasis_of_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_eigenbasis_of_finrank_eq

#check @TopComb.UnitaryRep.exists_real_isometry
/--
info: 'TopComb.UnitaryRep.exists_real_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_real_isometry

#check @TopComb.UnitaryRep.exists_degree_one_of_sum
/--
info: 'TopComb.UnitaryRep.exists_degree_one_of_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_degree_one_of_sum

#check @TopComb.RadialMap
/--
info: 'TopComb.RadialMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap

#check @TopComb.RadialMap.coe_mk
/--
info: 'TopComb.RadialMap.coe_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.coe_mk

#check @TopComb.RadialMap.ext
/--
info: 'TopComb.RadialMap.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.ext

#check @TopComb.RadialMap.continuous
/--
info: 'TopComb.RadialMap.continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.continuous

#check @TopComb.RadialMap.norm_map
/--
info: 'TopComb.RadialMap.norm_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.norm_map

#check @TopComb.RadialMap.map_smul
/--
info: 'TopComb.RadialMap.map_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.map_smul

#check @TopComb.RadialMap.map_zero
/--
info: 'TopComb.RadialMap.map_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.map_zero

#check @TopComb.RadialMap.id
/--
info: 'TopComb.RadialMap.id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.id

#check @TopComb.RadialMap.id_apply
/--
info: 'TopComb.RadialMap.id_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.id_apply

#check @TopComb.RadialMap.comp
/--
info: 'TopComb.RadialMap.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.comp

#check @TopComb.RadialMap.comp_apply
/--
info: 'TopComb.RadialMap.comp_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.comp_apply

#check @TopComb.RadialMap.ofIsometry
/--
info: 'TopComb.RadialMap.ofIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.ofIsometry

#check @TopComb.RadialMap.ofIsometry_apply
/--
info: 'TopComb.RadialMap.ofIsometry_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.ofIsometry_apply

#check @TopComb.RadialMap.map_mem_sphere
/--
info: 'TopComb.RadialMap.map_mem_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.map_mem_sphere

#check @TopComb.RadialMap.sphereMap
/--
info: 'TopComb.RadialMap.sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.sphereMap

#check @TopComb.RadialMap.coe_sphereMap
/--
info: 'TopComb.RadialMap.coe_sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.coe_sphereMap

#check @TopComb.RadialMap.ofSphereMap
/--
info: 'TopComb.RadialMap.ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.ofSphereMap

#check @TopComb.RadialMap.ofSphereMap_coe
/--
info: 'TopComb.RadialMap.ofSphereMap_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.ofSphereMap_coe

#check @TopComb.RadialMap.sphereMap_ofSphereMap
/--
info: 'TopComb.RadialMap.sphereMap_ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.sphereMap_ofSphereMap

#check @TopComb.RadialMap.ext_sphere
/--
info: 'TopComb.RadialMap.ext_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.ext_sphere

#check @TopComb.RadialMap.ofSphereMap_equivariant
/--
info: 'TopComb.RadialMap.ofSphereMap_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.ofSphereMap_equivariant

#check @TopComb.RadialMap.restrict
/--
info: 'TopComb.RadialMap.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.restrict

#check @TopComb.RadialMap.restrict_apply
/--
info: 'TopComb.RadialMap.restrict_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.restrict_apply

#check @TopComb.RadialMap.prod
/--
info: 'TopComb.RadialMap.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.prod

#check @TopComb.RadialMap.prod_apply_fst
/--
info: 'TopComb.RadialMap.prod_apply_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.prod_apply_fst

#check @TopComb.RadialMap.prod_apply_snd
/--
info: 'TopComb.RadialMap.prod_apply_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.prod_apply_snd

#check @TopComb.RadialMap.degree
/--
info: 'TopComb.RadialMap.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree

#check @TopComb.RadialMap.degree_eq_sphereDegree
/--
info: 'TopComb.RadialMap.degree_eq_sphereDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_eq_sphereDegree

#check @TopComb.RadialMap.degree_of_subsingleton
/--
info: 'TopComb.RadialMap.degree_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_of_subsingleton

#check @TopComb.RadialMap.degree_ofSphereMap
/--
info: 'TopComb.RadialMap.degree_ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_ofSphereMap

#check @TopComb.RadialMap.degree_id
/--
info: 'TopComb.RadialMap.degree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_id

#check @TopComb.RadialMap.degree_comp
/--
info: 'TopComb.RadialMap.degree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_comp

#check @TopComb.RadialMap.degree_conj
/--
info: 'TopComb.RadialMap.degree_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_conj

#check @TopComb.RadialMap.exists_orientation
/--
info: 'TopComb.RadialMap.exists_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.exists_orientation

#check @TopComb.UnitaryRep.fixed
/--
info: 'TopComb.UnitaryRep.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed

#check @TopComb.UnitaryRep.mem_fixed
/--
info: 'TopComb.UnitaryRep.mem_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.mem_fixed

#check @TopComb.UnitaryRep.fixed_bot
/--
info: 'TopComb.UnitaryRep.fixed_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed_bot

#check @TopComb.UnitaryRep.Sphere
/--
info: 'TopComb.UnitaryRep.Sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.Sphere

#check @TopComb.UnitaryRep.Sphere.ext
/--
info: 'TopComb.UnitaryRep.Sphere.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.Sphere.ext

#check @TopComb.UnitaryRep.Sphere.coe_smul
/--
info: 'TopComb.UnitaryRep.Sphere.coe_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.Sphere.coe_smul

#check @TopComb.UnitaryRep.Sphere.norm_coe
/--
info: 'TopComb.UnitaryRep.Sphere.norm_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.Sphere.norm_coe

#check @TopComb.UnitaryRep.Sphere.continuous_coe
/--
info: 'TopComb.UnitaryRep.Sphere.continuous_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.Sphere.continuous_coe

#check @TopComb.UnitaryRep.toSphereMap
/--
info: 'TopComb.UnitaryRep.toSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.toSphereMap

#check @TopComb.UnitaryRep.radial
/--
info: 'TopComb.UnitaryRep.radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.radial

#check @TopComb.UnitaryRep.radial_coe
/--
info: 'TopComb.UnitaryRep.radial_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.radial_coe

#check @TopComb.UnitaryRep.radial_equivariant
/--
info: 'TopComb.UnitaryRep.radial_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.radial_equivariant

#check @TopComb.UnitaryRep.radial_mem_fixed
/--
info: 'TopComb.UnitaryRep.radial_mem_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.radial_mem_fixed

#check @TopComb.UnitaryRep.fixedRadial
/--
info: 'TopComb.UnitaryRep.fixedRadial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedRadial

#check @TopComb.UnitaryRep.coe_fixedRadial
/--
info: 'TopComb.UnitaryRep.coe_fixedRadial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.coe_fixedRadial

#check @TopComb.UnitaryRep.fixedSphereMap
/--
info: 'TopComb.UnitaryRep.fixedSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedSphereMap

#check @TopComb.UnitaryRep.fixedSphereHomeomorph
/--
info: 'TopComb.UnitaryRep.fixedSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedSphereHomeomorph

#check @TopComb.UnitaryRep.fixedSphereHomeomorph_fixedSphereMap
/--
info: 'TopComb.UnitaryRep.fixedSphereHomeomorph_fixedSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedSphereHomeomorph_fixedSphereMap

#check @TopComb.UnitaryRep.degree
/--
info: 'TopComb.UnitaryRep.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degree

#check @TopComb.UnitaryRep.fixedDegree
/--
info: 'TopComb.UnitaryRep.fixedDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree

#check @TopComb.UnitaryRep.degree_eq
/--
info: 'TopComb.UnitaryRep.degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degree_eq

#check @TopComb.UnitaryRep.fixedDegree_eq
/--
info: 'TopComb.UnitaryRep.fixedDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_eq

#check @TopComb.UnitaryRep.fixedDegree_bot
/--
info: 'TopComb.UnitaryRep.fixedDegree_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_bot

#check @TopComb.RadialMap.complexDegree_prod
/--
info: 'TopComb.RadialMap.complexDegree_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.complexDegree_prod

#check @TopComb.UnitaryRep.ofRadial
/--
info: 'TopComb.UnitaryRep.ofRadial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.ofRadial

#check @TopComb.UnitaryRep.radial_ofRadial
/--
info: 'TopComb.UnitaryRep.radial_ofRadial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.radial_ofRadial

#check @TopComb.UnitaryRep.compMap
/--
info: 'TopComb.UnitaryRep.compMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.compMap

#check @TopComb.UnitaryRep.compMap_apply
/--
info: 'TopComb.UnitaryRep.compMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.compMap_apply

#check @TopComb.UnitaryRep.sumRep
/--
info: 'TopComb.UnitaryRep.sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.sumRep

#check @TopComb.UnitaryRep.sumRep_apply
/--
info: 'TopComb.UnitaryRep.sumRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.sumRep_apply

#check @TopComb.UnitaryRep.joinMap
/--
info: 'TopComb.UnitaryRep.joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.joinMap

#check @TopComb.UnitaryRep.fixedSumEquiv
/--
info: 'TopComb.UnitaryRep.fixedSumEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedSumEquiv

#check @TopComb.UnitaryRep.finrank_fixed_eq_of_fixedDegree_ne_zero
/--
info: 'TopComb.UnitaryRep.finrank_fixed_eq_of_fixedDegree_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finrank_fixed_eq_of_fixedDegree_ne_zero

#check @TopComb.UnitaryRep.finrank_fixed_sumRep
/--
info: 'TopComb.UnitaryRep.finrank_fixed_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finrank_fixed_sumRep

#check @TopComb.UnitaryRep.fixedDegree_compMap
/--
info: 'TopComb.UnitaryRep.fixedDegree_compMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_compMap

#check @TopComb.UnitaryRep.fixedDegree_joinMap
/--
info: 'TopComb.UnitaryRep.fixedDegree_joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_joinMap

#check @TopComb.UnitaryRep.fixedDegree_id
/--
info: 'TopComb.UnitaryRep.fixedDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_id

#check @TopComb.UnitaryRep.fixed_comp
/--
info: 'TopComb.UnitaryRep.fixed_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed_comp

#check @TopComb.UnitaryRep.pullback
/--
info: 'TopComb.UnitaryRep.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.pullback

#check @TopComb.UnitaryRep.degree_pullback
/--
info: 'TopComb.UnitaryRep.degree_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degree_pullback

#check @TopComb.UnitaryRep.fixedDegree_pullback
/--
info: 'TopComb.UnitaryRep.fixedDegree_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_pullback

#check @TopComb.UnitaryRep.powerCircle
/--
info: 'TopComb.UnitaryRep.powerCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.powerCircle

#check @TopComb.UnitaryRep.powerCircle_apply
/--
info: 'TopComb.UnitaryRep.powerCircle_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.powerCircle_apply

#check @TopComb.UnitaryRep.continuous_powerCircle
/--
info: 'TopComb.UnitaryRep.continuous_powerCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.continuous_powerCircle

#check @TopComb.UnitaryRep.exists_powerCircle_ne_one
/--
info: 'TopComb.UnitaryRep.exists_powerCircle_ne_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_powerCircle_ne_one

#check @TopComb.UnitaryRep.character_ne_one
/--
info: 'TopComb.UnitaryRep.character_ne_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.character_ne_one

#check @TopComb.UnitaryRep.fixed_powerCircle_eq
/--
info: 'TopComb.UnitaryRep.fixed_powerCircle_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed_powerCircle_eq

#check @TopComb.UnitaryRep.natAbs_degree_eq_of_torus
/--
info: 'TopComb.UnitaryRep.natAbs_degree_eq_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.natAbs_degree_eq_of_torus

#check @TopComb.UnitaryRep.map_mem_fixed_of_normal
/--
info: 'TopComb.UnitaryRep.map_mem_fixed_of_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.map_mem_fixed_of_normal

#check @TopComb.UnitaryRep.normalRep
/--
info: 'TopComb.UnitaryRep.normalRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.normalRep

#check @TopComb.UnitaryRep.coe_normalRep
/--
info: 'TopComb.UnitaryRep.coe_normalRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.coe_normalRep

#check @TopComb.UnitaryRep.quotientRep
/--
info: 'TopComb.UnitaryRep.quotientRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.quotientRep

#check @TopComb.UnitaryRep.quotientRep_mk
/--
info: 'TopComb.UnitaryRep.quotientRep_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.quotientRep_mk

#check @TopComb.UnitaryRep.continuous_quotientRep_apply
/--
info: 'TopComb.UnitaryRep.continuous_quotientRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.continuous_quotientRep_apply

#check @TopComb.UnitaryRep.quotientMap
/--
info: 'TopComb.UnitaryRep.quotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.quotientMap

#check @TopComb.UnitaryRep.preimageSubgroup
/--
info: 'TopComb.UnitaryRep.preimageSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.preimageSubgroup

#check @TopComb.UnitaryRep.le_preimageSubgroup
/--
info: 'TopComb.UnitaryRep.le_preimageSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.le_preimageSubgroup

#check @TopComb.UnitaryRep.preimageSubgroup_le
/--
info: 'TopComb.UnitaryRep.preimageSubgroup_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.preimageSubgroup_le

#check @TopComb.UnitaryRep.preimageSubgroup_top
/--
info: 'TopComb.UnitaryRep.preimageSubgroup_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.preimageSubgroup_top

#check @TopComb.UnitaryRep.fixedQuotientEquiv
/--
info: 'TopComb.UnitaryRep.fixedQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedQuotientEquiv

#check @TopComb.UnitaryRep.degree_quotientMap
/--
info: 'TopComb.UnitaryRep.degree_quotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degree_quotientMap

#check @TopComb.UnitaryRep.fixedDegree_quotientMap
/--
info: 'TopComb.UnitaryRep.fixedDegree_quotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_quotientMap

#check @TopComb.UnitaryRep.natAbs_fixedDegree_eq_of_torus_quotient
/--
info: 'TopComb.UnitaryRep.natAbs_fixedDegree_eq_of_torus_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.natAbs_fixedDegree_eq_of_torus_quotient

#check @TopComb.UnitaryRep.map_mem_moved
/--
info: 'TopComb.UnitaryRep.map_mem_moved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.map_mem_moved

#check @TopComb.UnitaryRep.exists_characterBasis
/--
info: 'TopComb.UnitaryRep.exists_characterBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_characterBasis

#check @TopComb.UnitaryRep.exists_isWeightBasis
/--
info: 'TopComb.UnitaryRep.exists_isWeightBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_isWeightBasis

#check @TopComb.UnitaryRep.moved
/--
info: 'TopComb.UnitaryRep.moved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.moved

#check @TopComb.UnitaryRep.eq_zero_of_mem_moved
/--
info: 'TopComb.UnitaryRep.eq_zero_of_mem_moved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.eq_zero_of_mem_moved

#check @TopComb.UnitaryRep.IsWeightBasis
/--
info: 'TopComb.UnitaryRep.IsWeightBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.IsWeightBasis

#check @TopComb.UnitaryRep.IsWeightBasis.ne_zero
/--
info: 'TopComb.UnitaryRep.IsWeightBasis.ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.IsWeightBasis.ne_zero

#check @TopComb.UnitaryRep.degree_mul_prod_weights
/--
info: 'TopComb.UnitaryRep.degree_mul_prod_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degree_mul_prod_weights

#check @TopComb.RadialMap.weightAction
/--
info: 'TopComb.RadialMap.weightAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.weightAction

#check @TopComb.RadialMap.weightAction_fst
/--
info: 'TopComb.RadialMap.weightAction_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.weightAction_fst

#check @TopComb.RadialMap.weightAction_snd
/--
info: 'TopComb.RadialMap.weightAction_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.weightAction_snd

#check @TopComb.RadialMap.ext_coord
/--
info: 'TopComb.RadialMap.ext_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.ext_coord

#check @TopComb.RadialMap.prod_pows_weightAction
/--
info: 'TopComb.RadialMap.prod_pows_weightAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.prod_pows_weightAction

#check @TopComb.RadialMap.degree_mul_prod_weights
/--
info: 'TopComb.RadialMap.degree_mul_prod_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_mul_prod_weights

#check @TopComb.UnitaryRep.partSphere
/--
info: 'TopComb.UnitaryRep.partSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.partSphere

#check @TopComb.UnitaryRep.isEmpty_partSphere
/--
info: 'TopComb.UnitaryRep.isEmpty_partSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isEmpty_partSphere

#check @TopComb.UnitaryRep.exists_homotopyEquiv_of_orthogonal_sum
/--
info: 'TopComb.UnitaryRep.exists_homotopyEquiv_of_orthogonal_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_homotopyEquiv_of_orthogonal_sum

#check @TopComb.UnitaryRep.eigenPart
/--
info: 'TopComb.UnitaryRep.eigenPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.eigenPart

#check @TopComb.UnitaryRep.kernelPart
/--
info: 'TopComb.UnitaryRep.kernelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.kernelPart

#check @TopComb.UnitaryRep.map_mem_kernelPart
/--
info: 'TopComb.UnitaryRep.map_mem_kernelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.map_mem_kernelPart

#check @TopComb.UnitaryRep.isOrtho_eigenPart
/--
info: 'TopComb.UnitaryRep.isOrtho_eigenPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isOrtho_eigenPart

#check @TopComb.UnitaryRep.orthogonalFamily_kernelPart
/--
info: 'TopComb.UnitaryRep.orthogonalFamily_kernelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.orthogonalFamily_kernelPart

#check @TopComb.UnitaryRep.kernelPart_eq_bot
/--
info: 'TopComb.UnitaryRep.kernelPart_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.kernelPart_eq_bot

#check @TopComb.UnitaryRep.iSup_kernelPart
/--
info: 'TopComb.UnitaryRep.iSup_kernelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.iSup_kernelPart

#check @TopComb.UnitaryRep.exists_homotopyEquiv_of_kernelPart
/--
info: 'TopComb.UnitaryRep.exists_homotopyEquiv_of_kernelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_homotopyEquiv_of_kernelPart
