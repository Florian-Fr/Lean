module

import TopComb.CechBorel.CayleyPlane.DiskProducts
import TopComb.CechBorel.CayleyPlane.HopfInvariantRing
import TopComb.CechBorel.CayleyPlane.HopfSpaceChart
import TopComb.CechBorel.CayleyPlane.HopfSpaceRing
import TopComb.CechBorel.CayleyPlane.HopfSpaceSymmetry
import TopComb.CechBorel.CayleyPlane.HopfSpaceLinear
import TopComb.CechBorel.CayleyPlane.Octonions
import TopComb.CechBorel.CayleyPlane.QuaternionAction
import TopComb.CechBorel.CayleyPlane.QuaternionicPlane
import TopComb.CechBorel.CayleyPlane.MoufangAction
import TopComb.CechBorel.CayleyPlane.CayleyPlanePowers
import TopComb.CechBorel.CayleyPlane.ConnectingNaturality
import TopComb.CechBorel.CayleyPlane.SphereAxes
import TopComb.CechBorel.CayleyPlane.IsometryDegrees
import TopComb.CechBorel.CayleyPlane.ReflectionCones
import TopComb.CechBorel.CayleyPlane.ReflectionConeActions
import TopComb.CechBorel.CayleyPlane.ReflectionConeExamples
import TopComb.CechBorel.CayleyPlane.ReflectionConeOne
import TopComb.CechBorel.CayleyPlane.TripleProducts

/-!
# The Cayley projective plane and mapping cones of Hopf constructions

The statements of `TopComb/CechBorel/CayleyPlane`: each `#print axioms` is guarded to list at
most Lean's three standard axioms.
-/

#check TopComb.Cech.IsModuleGenerator
/--
info: 'TopComb.Cech.IsModuleGenerator' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModuleGenerator

#check TopComb.Cech.IsModuleGenerator.exists_unit
/--
info: 'TopComb.Cech.IsModuleGenerator.exists_unit' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModuleGenerator.exists_unit

#check TopComb.Cech.relPull
/--
info: 'TopComb.Cech.relPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relPull

#check TopComb.Cech.relProd
/--
info: 'TopComb.Cech.relProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relProd

#check TopComb.Cech.exists_unitDisk_cube
/--
info: 'TopComb.Cech.exists_unitDisk_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_unitDisk_cube

#check TopComb.Cech.isLerayHirsch_unitDisk
/--
info: 'TopComb.Cech.isLerayHirsch_unitDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirsch_unitDisk

#check TopComb.Cech.isModuleGenerator_lof
/--
info: 'TopComb.Cech.isModuleGenerator_lof' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModuleGenerator_lof

#check TopComb.Cech.isModuleGenerator_diskCross
/--
info: 'TopComb.Cech.isModuleGenerator_diskCross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModuleGenerator_diskCross

#check TopComb.Cech.HasHopfRing
/--
info: 'TopComb.Cech.HasHopfRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasHopfRing

#check TopComb.Cech.HasHopfRing.isCohomologyProjectiveSpace
/--
info: 'TopComb.Cech.HasHopfRing.isCohomologyProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasHopfRing.isCohomologyProjectiveSpace

#check TopComb.Cech.HasHopfRing.cup_eq_zero
/--
info: 'TopComb.Cech.HasHopfRing.cup_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasHopfRing.cup_eq_zero

#check TopComb.KTheory.BiradialMap.diskLeft
/--
info: 'TopComb.KTheory.BiradialMap.diskLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BiradialMap.diskLeft

#check TopComb.KTheory.BiradialMap.diskRight
/--
info: 'TopComb.KTheory.BiradialMap.diskRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BiradialMap.diskRight

#check TopComb.KTheory.HopfSpace.base
/--
info: 'TopComb.KTheory.HopfSpace.base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.base

#check TopComb.KTheory.HopfSpace.halfSphere
/--
info: 'TopComb.KTheory.HopfSpace.halfSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.halfSphere

#check TopComb.KTheory.HopfSpace.diskChart
/--
info: 'TopComb.KTheory.HopfSpace.diskChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.diskChart

#check TopComb.KTheory.HopfSpace.diskChart_upper
/--
info: 'TopComb.KTheory.HopfSpace.diskChart_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.diskChart_upper

#check TopComb.KTheory.HopfSpace.diskChart_lower
/--
info: 'TopComb.KTheory.HopfSpace.diskChart_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.diskChart_lower

#check TopComb.KTheory.relForget
/--
info: 'TopComb.KTheory.relForget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.relForget

#check TopComb.KTheory.bijective_relForget_ballCompl
/--
info: 'TopComb.KTheory.bijective_relForget_ballCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bijective_relForget_ballCompl

#check TopComb.KTheory.bijective_relPull_coe
/--
info: 'TopComb.KTheory.bijective_relPull_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bijective_relPull_coe

#check TopComb.KTheory.HopfSpace.bijective_relPull_proj
/--
info: 'TopComb.KTheory.HopfSpace.bijective_relPull_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.bijective_relPull_proj

#check TopComb.KTheory.HopfSpace.bijective_relPull_diskChart
/--
info: 'TopComb.KTheory.HopfSpace.bijective_relPull_diskChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.bijective_relPull_diskChart

#check TopComb.KTheory.HopfSpace.sphereRestrict
/--
info: 'TopComb.KTheory.HopfSpace.sphereRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.sphereRestrict

#check TopComb.KTheory.HopfSpace.baseHomeomorph
/--
info: 'TopComb.KTheory.HopfSpace.baseHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.baseHomeomorph

#check TopComb.KTheory.HopfSpace.bijective_relForget_base
/--
info: 'TopComb.KTheory.HopfSpace.bijective_relForget_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.bijective_relForget_base

#check TopComb.KTheory.HopfSpace.halfSphereHomeomorph
/--
info: 'TopComb.KTheory.HopfSpace.halfSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.halfSphereHomeomorph

#check TopComb.KTheory.HopfSpace.exists_relForget_halfSphere
/--
info: 'TopComb.KTheory.HopfSpace.exists_relForget_halfSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.exists_relForget_halfSphere

#check TopComb.KTheory.HopfSpace.isModuleGenerator_disk
/--
info: 'TopComb.KTheory.HopfSpace.isModuleGenerator_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.isModuleGenerator_disk

#check TopComb.KTheory.HopfSpace.poleReflection
/--
info: 'TopComb.KTheory.HopfSpace.poleReflection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.poleReflection

#check TopComb.KTheory.HopfSpace.diskChart_left
/--
info: 'TopComb.KTheory.HopfSpace.diskChart_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.diskChart_left

#check TopComb.KTheory.HopfSpace.diskChart_right
/--
info: 'TopComb.KTheory.HopfSpace.diskChart_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.diskChart_right

#check TopComb.KTheory.HopfSpace.eq_relPull_snd
/--
info: 'TopComb.KTheory.HopfSpace.eq_relPull_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.eq_relPull_snd

#check TopComb.KTheory.HopfSpace.eq_relPull_fst
/--
info: 'TopComb.KTheory.HopfSpace.eq_relPull_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.eq_relPull_fst

#check TopComb.KTheory.HopfSpace.hasHopfRing
/--
info: 'TopComb.KTheory.HopfSpace.hasHopfRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.hasHopfRing

#check TopComb.KTheory.HopfSpace.isCohomologyProjectiveSpace
/--
info: 'TopComb.KTheory.HopfSpace.isCohomologyProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.isCohomologyProjectiveSpace

#check TopComb.KTheory.doubleIsometry
/--
info: 'TopComb.KTheory.doubleIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.doubleIsometry

#check TopComb.KTheory.BiradialMap.IsometricHom
/--
info: 'TopComb.KTheory.BiradialMap.IsometricHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BiradialMap.IsometricHom

#check TopComb.KTheory.HopfSpace.mapFun
/--
info: 'TopComb.KTheory.HopfSpace.mapFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.mapFun

#check TopComb.KTheory.HopfSpace.map
/--
info: 'TopComb.KTheory.HopfSpace.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.map

#check TopComb.KTheory.IsometricAction
/--
info: 'TopComb.KTheory.IsometricAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction

#check TopComb.KTheory.IsometricAction.hom
/--
info: 'TopComb.KTheory.IsometricAction.hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction.hom

#check TopComb.KTheory.IsometricAction.comp
/--
info: 'TopComb.KTheory.IsometricAction.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction.comp

#check TopComb.KTheory.IsometricAction.mulAction
/--
info: 'TopComb.KTheory.IsometricAction.mulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction.mulAction

#check TopComb.KTheory.IsometricAction.continuousSMul
/--
info: 'TopComb.KTheory.IsometricAction.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction.continuousSMul

#check TopComb.KTheory.IsometricAction.range_map_eq_fixedPoints
/--
info: 'TopComb.KTheory.IsometricAction.range_map_eq_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction.range_map_eq_fixedPoints

#check TopComb.KTheory.IsometricAction.fixedPointsHomeomorph
/--
info: 'TopComb.KTheory.IsometricAction.fixedPointsHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction.fixedPointsHomeomorph

#check TopComb.KTheory.IsometricAction.fixedPointsHomeomorphSum
/--
info: 'TopComb.KTheory.IsometricAction.fixedPointsHomeomorphSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction.fixedPointsHomeomorphSum

#check TopComb.KTheory.cyclicHom
/--
info: 'TopComb.KTheory.cyclicHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cyclicHom

#check TopComb.KTheory.IsometricAction.cyclic
/--
info: 'TopComb.KTheory.IsometricAction.cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsometricAction.cyclic

#check TopComb.KTheory.bijective_relPull_of_linearIsometry
/--
info: 'TopComb.KTheory.bijective_relPull_of_linearIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bijective_relPull_of_linearIsometry

#check TopComb.KTheory.HopfSpace.isCohomologyProjectiveSpace_of_linearIsometry
/--
info: 'TopComb.KTheory.HopfSpace.isCohomologyProjectiveSpace_of_linearIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.isCohomologyProjectiveSpace_of_linearIsometry

#check TopComb.KTheory.Cayley
/--
info: 'TopComb.KTheory.Cayley' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Cayley

#check TopComb.KTheory.cayley_mk_mul_mk
/--
info: 'TopComb.KTheory.cayley_mk_mul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cayley_mk_mul_mk

#check TopComb.KTheory.cayleyMul
/--
info: 'TopComb.KTheory.cayleyMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cayleyMul

#check TopComb.KTheory.quaternionMul
/--
info: 'TopComb.KTheory.quaternionMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.quaternionMul

#check TopComb.KTheory.CayleyPlane
/--
info: 'TopComb.KTheory.CayleyPlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CayleyPlane

#check TopComb.KTheory.QuaternionPlane
/--
info: 'TopComb.KTheory.QuaternionPlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.QuaternionPlane

#check TopComb.KTheory.isCohomologyProjectiveSpace_cayleyPlane
/--
info: 'TopComb.KTheory.isCohomologyProjectiveSpace_cayleyPlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isCohomologyProjectiveSpace_cayleyPlane

#check TopComb.KTheory.isCohomologyProjectiveSpace_quaternionPlane
/--
info: 'TopComb.KTheory.isCohomologyProjectiveSpace_quaternionPlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isCohomologyProjectiveSpace_quaternionPlane

#check TopComb.KTheory.conjCayley
/--
info: 'TopComb.KTheory.conjCayley' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjCayley

#check TopComb.KTheory.conjRep
/--
info: 'TopComb.KTheory.conjRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjRep

#check TopComb.KTheory.conjAction
/--
info: 'TopComb.KTheory.conjAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjAction

#check TopComb.KTheory.quaternionEmb
/--
info: 'TopComb.KTheory.quaternionEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.quaternionEmb

#check TopComb.KTheory.quaternionIsometry
/--
info: 'TopComb.KTheory.quaternionIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.quaternionIsometry

#check TopComb.KTheory.commute_iff_exists
/--
info: 'TopComb.KTheory.commute_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.commute_iff_exists

#check TopComb.KTheory.exists_direction
/--
info: 'TopComb.KTheory.exists_direction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_direction

#check TopComb.KTheory.conjCayley_eq_self_iff_mem_range
/--
info: 'TopComb.KTheory.conjCayley_eq_self_iff_mem_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjCayley_eq_self_iff_mem_range

#check TopComb.KTheory.quaternionHom
/--
info: 'TopComb.KTheory.quaternionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.quaternionHom

#check TopComb.KTheory.conjActionZPowers
/--
info: 'TopComb.KTheory.conjActionZPowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjActionZPowers

#check TopComb.KTheory.nonempty_homeomorph_fixedPoints_conjAction
/--
info: 'TopComb.KTheory.nonempty_homeomorph_fixedPoints_conjAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.nonempty_homeomorph_fixedPoints_conjAction

#check TopComb.KTheory.neg_one_smul_cayleyPlane
/--
info: 'TopComb.KTheory.neg_one_smul_cayleyPlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.neg_one_smul_cayleyPlane

#check TopComb.KTheory.conjCyclicAction
/--
info: 'TopComb.KTheory.conjCyclicAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjCyclicAction

#check TopComb.KTheory.nonempty_homeomorph_fixedPoints_conjCyclicAction
/--
info: 'TopComb.KTheory.nonempty_homeomorph_fixedPoints_conjCyclicAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.nonempty_homeomorph_fixedPoints_conjCyclicAction

#check TopComb.KTheory.exists_unitary_pow_eq_neg_one
/--
info: 'TopComb.KTheory.exists_unitary_pow_eq_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_unitary_pow_eq_neg_one

#check TopComb.KTheory.QuaternionCoordinates
/--
info: 'TopComb.KTheory.QuaternionCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.QuaternionCoordinates

#check TopComb.KTheory.quaternionPoint
/--
info: 'TopComb.KTheory.quaternionPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.quaternionPoint

#check TopComb.KTheory.quaternionLine
/--
info: 'TopComb.KTheory.quaternionLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.quaternionLine

#check TopComb.KTheory.quaternionPoint_eq_iff
/--
info: 'TopComb.KTheory.quaternionPoint_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.quaternionPoint_eq_iff

#check TopComb.KTheory.quaternionPlaneHomeomorph
/--
info: 'TopComb.KTheory.quaternionPlaneHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.quaternionPlaneHomeomorph

#check TopComb.KTheory.isCohomologyProjectiveSpace_quaternionicProjectiveSpace_two
/--
info: 'TopComb.KTheory.isCohomologyProjectiveSpace_quaternionicProjectiveSpace_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isCohomologyProjectiveSpace_quaternionicProjectiveSpace_two

#check TopComb.KTheory.exists_conjCyclicAction_homeomorph
/--
info: 'TopComb.KTheory.exists_conjCyclicAction_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_conjCyclicAction_homeomorph

#check TopComb.KTheory.cayleyPow
/--
info: 'TopComb.KTheory.cayleyPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cayleyPow

#check TopComb.KTheory.leftMul
/--
info: 'TopComb.KTheory.leftMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.leftMul

#check TopComb.KTheory.rightMul
/--
info: 'TopComb.KTheory.rightMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.rightMul

#check TopComb.KTheory.sandwich
/--
info: 'TopComb.KTheory.sandwich' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.sandwich

#check TopComb.KTheory.moufangAction
/--
info: 'TopComb.KTheory.moufangAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.moufangAction

#check TopComb.KTheory.star_cayley
/--
info: 'TopComb.KTheory.star_cayley' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.star_cayley

#check TopComb.KTheory.mul_mul_eq_self_iff
/--
info: 'TopComb.KTheory.mul_mul_eq_self_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.mul_mul_eq_self_iff

#check TopComb.KTheory.planeCompl
/--
info: 'TopComb.KTheory.planeCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.planeCompl

#check TopComb.KTheory.eq_neg_one_of_cayleyPow_two
/--
info: 'TopComb.KTheory.eq_neg_one_of_cayleyPow_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_neg_one_of_cayleyPow_two

#check TopComb.KTheory.ne_smul_one_of_cayleyPow
/--
info: 'TopComb.KTheory.ne_smul_one_of_cayleyPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.ne_smul_one_of_cayleyPow

#check TopComb.KTheory.nonempty_homeomorph_fixedPoints_moufangAction_two
/--
info: 'TopComb.KTheory.nonempty_homeomorph_fixedPoints_moufangAction_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.nonempty_homeomorph_fixedPoints_moufangAction_two

#check TopComb.KTheory.nonempty_homeomorph_fixedPoints_moufangAction_odd
/--
info: 'TopComb.KTheory.nonempty_homeomorph_fixedPoints_moufangAction_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.nonempty_homeomorph_fixedPoints_moufangAction_odd

#check TopComb.KTheory.exists_cayleyPow_eq_one
/--
info: 'TopComb.KTheory.exists_cayleyPow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_cayleyPow_eq_one

#check TopComb.CechBorel.exists_ringPower_ne_zero_of_sphere_six
/--
info: 'TopComb.CechBorel.exists_ringPower_ne_zero_of_sphere_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_ringPower_ne_zero_of_sphere_six

#check TopComb.CechBorel.componentSet_eq_of_isClopen
/--
info: 'TopComb.CechBorel.componentSet_eq_of_isClopen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.componentSet_eq_of_isClopen

#check TopComb.CechBorel.sphereHomeomorphPreimage
/--
info: 'TopComb.CechBorel.sphereHomeomorphPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sphereHomeomorphPreimage

#check TopComb.CechBorel.exists_componentSet_eq
/--
info: 'TopComb.CechBorel.exists_componentSet_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_componentSet_eq

#check TopComb.CechBorel.exists_ringPower_cayleyPlane_ne_zero
/--
info: 'TopComb.CechBorel.exists_ringPower_cayleyPlane_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_ringPower_cayleyPlane_ne_zero

#check TopComb.CechBorel.card_components_cayleyPlane_le_two
/--
info: 'TopComb.CechBorel.card_components_cayleyPlane_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_components_cayleyPlane_le_two

#check TopComb.CechBorel.sphere_degree_eq_zero_or_six
/--
info: 'TopComb.CechBorel.sphere_degree_eq_zero_or_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sphere_degree_eq_zero_or_six

#check TopComb.Cech.cohomologyToIn_cohomologyInIsoOfClosed
/--
info: 'TopComb.Cech.cohomologyToIn_cohomologyInIsoOfClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_cohomologyInIsoOfClosed

#check TopComb.Cech.relPull_closedConnecting
/--
info: 'TopComb.Cech.relPull_closedConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relPull_closedConnecting

#check TopComb.KTheory.onePointHomeomorphSphere
/--
info: 'TopComb.KTheory.onePointHomeomorphSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.onePointHomeomorphSphere

#check TopComb.KTheory.groupMap_const_eq_zero
/--
info: 'TopComb.KTheory.groupMap_const_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.groupMap_const_eq_zero

#check TopComb.KTheory.groupMap_axes_add
/--
info: 'TopComb.KTheory.groupMap_axes_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.groupMap_axes_add

#check TopComb.KTheory.boundaryHomeomorph
/--
info: 'TopComb.KTheory.boundaryHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.boundaryHomeomorph

#check TopComb.KTheory.relPull_diskRight_add_diskLeft
/--
info: 'TopComb.KTheory.relPull_diskRight_add_diskLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.relPull_diskRight_add_diskLeft

#check TopComb.KTheory.isometryDisk
/--
info: 'TopComb.KTheory.isometryDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isometryDisk

#check TopComb.KTheory.relPull_reflection
/--
info: 'TopComb.KTheory.relPull_reflection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.relPull_reflection

#check TopComb.KTheory.exists_relPull_eq_det_smul
/--
info: 'TopComb.KTheory.exists_relPull_eq_det_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_relPull_eq_det_smul

#check TopComb.KTheory.reflectionMap
/--
info: 'TopComb.KTheory.reflectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.reflectionMap

#check TopComb.KTheory.reflectionMap_isometry
/--
info: 'TopComb.KTheory.reflectionMap_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.reflectionMap_isometry

#check TopComb.KTheory.ReflectionCone
/--
info: 'TopComb.KTheory.ReflectionCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.ReflectionCone

#check TopComb.KTheory.relPull_diskLeft_reflectionMap
/--
info: 'TopComb.KTheory.relPull_diskLeft_reflectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.relPull_diskLeft_reflectionMap

#check TopComb.KTheory.relPull_diskRight_reflectionMap
/--
info: 'TopComb.KTheory.relPull_diskRight_reflectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.relPull_diskRight_reflectionMap

#check TopComb.KTheory.hasHopfRing_reflectionCone_even
/--
info: 'TopComb.KTheory.hasHopfRing_reflectionCone_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.hasHopfRing_reflectionCone_even

#check TopComb.KTheory.hasHopfRing_reflectionCone_odd
/--
info: 'TopComb.KTheory.hasHopfRing_reflectionCone_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.hasHopfRing_reflectionCone_odd

#check TopComb.KTheory.isCohomologyProjectiveSpace_reflectionCone
/--
info: 'TopComb.KTheory.isCohomologyProjectiveSpace_reflectionCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isCohomologyProjectiveSpace_reflectionCone

#check TopComb.KTheory.isUnit_two_zmod
/--
info: 'TopComb.KTheory.isUnit_two_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isUnit_two_zmod

#check TopComb.KTheory.reflectionHom
/--
info: 'TopComb.KTheory.reflectionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.reflectionHom

#check TopComb.KTheory.reflectionAction
/--
info: 'TopComb.KTheory.reflectionAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.reflectionAction

#check TopComb.KTheory.continuousSMul_reflectionAction
/--
info: 'TopComb.KTheory.continuousSMul_reflectionAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.continuousSMul_reflectionAction

#check TopComb.KTheory.reflectionFixedPoints
/--
info: 'TopComb.KTheory.reflectionFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.reflectionFixedPoints

#check TopComb.KTheory.fixedSubspace
/--
info: 'TopComb.KTheory.fixedSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.fixedSubspace

#check TopComb.KTheory.nonempty_homeomorph_fixedPoints_reflectionAction
/--
info: 'TopComb.KTheory.nonempty_homeomorph_fixedPoints_reflectionAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.nonempty_homeomorph_fixedPoints_reflectionAction

#check TopComb.KTheory.reflectionConeCongr
/--
info: 'TopComb.KTheory.reflectionConeCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.reflectionConeCongr

#check TopComb.KTheory.orthogonalIsometry
/--
info: 'TopComb.KTheory.orthogonalIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.orthogonalIsometry

#check TopComb.KTheory.orthogonalReflectionAction
/--
info: 'TopComb.KTheory.orthogonalReflectionAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.orthogonalReflectionAction

#check TopComb.KTheory.card_reflectionCone_of_subsingleton
/--
info: 'TopComb.KTheory.card_reflectionCone_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.card_reflectionCone_of_subsingleton

#check TopComb.KTheory.exists_rotation
/--
info: 'TopComb.KTheory.exists_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_rotation

#check TopComb.KTheory.exists_cyclic_reflectionAction
/--
info: 'TopComb.KTheory.exists_cyclic_reflectionAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_cyclic_reflectionAction

#check TopComb.KTheory.card_fixedPoints_reflectionAction
/--
info: 'TopComb.KTheory.card_fixedPoints_reflectionAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.card_fixedPoints_reflectionAction

#check TopComb.KTheory.ringPower_reflectionCone_four_eq_zero
/--
info: 'TopComb.KTheory.ringPower_reflectionCone_four_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.ringPower_reflectionCone_four_eq_zero

#check TopComb.KTheory.subsingleton_group_reflectionCone_three
/--
info: 'TopComb.KTheory.subsingleton_group_reflectionCone_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.subsingleton_group_reflectionCone_three

#check TopComb.KTheory.groupMap_reflectionHom_comp
/--
info: 'TopComb.KTheory.groupMap_reflectionHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.groupMap_reflectionHom_comp

#check TopComb.KTheory.groupMap_reflectionHom_two_four
/--
info: 'TopComb.KTheory.groupMap_reflectionHom_two_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.groupMap_reflectionHom_two_four

#check TopComb.KTheory.groupMap_fixedPoints_reflectionAction_eq_zero
/--
info: 'TopComb.KTheory.groupMap_fixedPoints_reflectionAction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.groupMap_fixedPoints_reflectionAction_eq_zero

#check TopComb.KTheory.exists_action_reflectionCone_four_zero
/--
info: 'TopComb.KTheory.exists_action_reflectionCone_four_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_action_reflectionCone_four_zero

#check TopComb.KTheory.restriction_component_eq_zero
/--
info: 'TopComb.KTheory.restriction_component_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.restriction_component_eq_zero

#check TopComb.KTheory.exists_action_reflectionCone_four_two
/--
info: 'TopComb.KTheory.exists_action_reflectionCone_four_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_action_reflectionCone_four_two

#check TopComb.KTheory.HopfSpace.retractionVector
/--
info: 'TopComb.KTheory.HopfSpace.retractionVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.retractionVector

#check TopComb.KTheory.HopfSpace.retraction
/--
info: 'TopComb.KTheory.HopfSpace.retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.retraction

#check TopComb.KTheory.HopfSpace.hasHopfRing_of_norm_smul
/--
info: 'TopComb.KTheory.HopfSpace.hasHopfRing_of_norm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.hasHopfRing_of_norm_smul

#check TopComb.KTheory.hasHopfRing_reflectionCone_one
/--
info: 'TopComb.KTheory.hasHopfRing_reflectionCone_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.hasHopfRing_reflectionCone_one

#check TopComb.KTheory.hasHopfRing_reflectionCone_of_odd
/--
info: 'TopComb.KTheory.hasHopfRing_reflectionCone_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.hasHopfRing_reflectionCone_of_odd

#check TopComb.KTheory.conjugate
/--
info: 'TopComb.KTheory.conjugate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjugate

#check TopComb.KTheory.IsUnitalProduct
/--
info: 'TopComb.KTheory.IsUnitalProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct

#check TopComb.KTheory.UnitTriples
/--
info: 'TopComb.KTheory.UnitTriples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.UnitTriples

#check TopComb.KTheory.IsUnitalProduct.mul_eq_one_iff
/--
info: 'TopComb.KTheory.IsUnitalProduct.mul_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.mul_eq_one_iff

#check TopComb.KTheory.IsUnitalProduct.mul_mul_eq_one_cyclic
/--
info: 'TopComb.KTheory.IsUnitalProduct.mul_mul_eq_one_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.mul_mul_eq_one_cyclic

#check TopComb.KTheory.IsUnitalProduct.mul_mul_eq_one_assoc
/--
info: 'TopComb.KTheory.IsUnitalProduct.mul_mul_eq_one_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.mul_mul_eq_one_assoc

#check TopComb.KTheory.IsUnitalProduct.triplesHomeomorph
/--
info: 'TopComb.KTheory.IsUnitalProduct.triplesHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.triplesHomeomorph

#check TopComb.KTheory.IsUnitalProduct.cyclicPermutation
/--
info: 'TopComb.KTheory.IsUnitalProduct.cyclicPermutation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.cyclicPermutation

#check TopComb.KTheory.IsUnitalProduct.triplesAction
/--
info: 'TopComb.KTheory.IsUnitalProduct.triplesAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.triplesAction

#check TopComb.KTheory.IsUnitalProduct.triplesAction_generator
/--
info: 'TopComb.KTheory.IsUnitalProduct.triplesAction_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.triplesAction_generator

#check TopComb.KTheory.IsUnitalProduct.exists_smul_eq_pow
/--
info: 'TopComb.KTheory.IsUnitalProduct.exists_smul_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.exists_smul_eq_pow

#check TopComb.KTheory.IsUnitalProduct.mul_mul_self_eq_one_iff
/--
info: 'TopComb.KTheory.IsUnitalProduct.mul_mul_self_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.mul_mul_self_eq_one_iff

#check TopComb.KTheory.IsUnitalProduct.fixedTriplesHomeomorph
/--
info: 'TopComb.KTheory.IsUnitalProduct.fixedTriplesHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.fixedTriplesHomeomorph

#check TopComb.KTheory.IsUnitalProduct.nonempty_homeomorph_fixedPoints_triples
/--
info: 'TopComb.KTheory.IsUnitalProduct.nonempty_homeomorph_fixedPoints_triples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.nonempty_homeomorph_fixedPoints_triples

#check TopComb.KTheory.IsUnitalProduct.contMDiff_triplesAction
/--
info: 'TopComb.KTheory.IsUnitalProduct.contMDiff_triplesAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsUnitalProduct.contMDiff_triplesAction

#check TopComb.KTheory.contDiff_mul_of_finiteDimensional
/--
info: 'TopComb.KTheory.contDiff_mul_of_finiteDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.contDiff_mul_of_finiteDimensional
