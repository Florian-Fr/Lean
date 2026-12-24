module

import TopComb.TransformationGroups.EquivariantFibration.Basic
import TopComb.TransformationGroups.EquivariantFibration.PartialLifts
import TopComb.TransformationGroups.EquivariantFibration.Numerable
import TopComb.TransformationGroups.EquivariantFibration.Transport
import TopComb.TransformationGroups.EquivariantFibration.OrbitTypes
import TopComb.TransformationGroups.EquivariantFibration.Shrinkable
import TopComb.TransformationGroups.EquivariantFibration.FiberHomotopyEquivalence

/-! Equivariant fibrations: the definition and closure properties, the local-to-global theorem,
transport in homogeneous spaces, spaces with one orbit type, and equivariant fibre homotopy
equivalences. -/

#check TopComb.HasEquivariantHomotopyLifting
/--
info: 'TopComb.HasEquivariantHomotopyLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantHomotopyLifting

#check TopComb.IsEquivariantFibration
/--
info: 'TopComb.IsEquivariantFibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration

#check TopComb.mappingPathSub
/--
info: 'TopComb.mappingPathSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mappingPathSub

#check TopComb.mem_mappingPathSub
/--
info: 'TopComb.mem_mappingPathSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_mappingPathSub

#check TopComb.isEquivariantFibration_of_liftingFunction
/--
info: 'TopComb.isEquivariantFibration_of_liftingFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_of_liftingFunction

#check TopComb.isEquivariantFibration_iff_exists_liftingFunction
/--
info: 'TopComb.isEquivariantFibration_iff_exists_liftingFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_iff_exists_liftingFunction

#check TopComb.IsEquivariantFibration.up
/--
info: 'TopComb.IsEquivariantFibration.up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.up

#check TopComb.IsEquivariantFibration.down
/--
info: 'TopComb.IsEquivariantFibration.down' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.down

#check EquivariantMap.prodMap
/--
info: 'EquivariantMap.prodMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.prodMap

#check EquivariantMap.prodMap_apply
/--
info: 'EquivariantMap.prodMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.prodMap_apply

#check TopComb.equivariantFiberProduct
/--
info: 'TopComb.equivariantFiberProduct' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantFiberProduct

#check TopComb.mem_equivariantFiberProduct
/--
info: 'TopComb.mem_equivariantFiberProduct' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_equivariantFiberProduct

#check TopComb.equivariantPullbackFst
/--
info: 'TopComb.equivariantPullbackFst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantPullbackFst

#check TopComb.equivariantPullbackFst_apply
/--
info: 'TopComb.equivariantPullbackFst_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantPullbackFst_apply

#check TopComb.equivariantPreimage
/--
info: 'TopComb.equivariantPreimage' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantPreimage

#check TopComb.mem_equivariantPreimage
/--
info: 'TopComb.mem_equivariantPreimage' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_equivariantPreimage

#check EquivariantMap.restrictPreimage
/--
info: 'EquivariantMap.restrictPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.restrictPreimage

#check EquivariantMap.coe_restrictPreimage
/--
info: 'EquivariantMap.coe_restrictPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.coe_restrictPreimage

#check TopComb.IsEquivariantFibration.comp
/--
info: 'TopComb.IsEquivariantFibration.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.comp

#check TopComb.IsEquivariantFibration.prodMap
/--
info: 'TopComb.IsEquivariantFibration.prodMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.prodMap

#check TopComb.IsEquivariantFibration.pullbackFst
/--
info: 'TopComb.IsEquivariantFibration.pullbackFst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.pullbackFst

#check TopComb.IsEquivariantFibration.restrictPreimage
/--
info: 'TopComb.IsEquivariantFibration.restrictPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.restrictPreimage

#check TopComb.IsEquivariantFibration.congr
/--
info: 'TopComb.IsEquivariantFibration.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.congr

#check TopComb.isEquivariantFibration_fst
/--
info: 'TopComb.isEquivariantFibration_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_fst

#check TopComb.IsEquivariantFibration.restrictSubgroup
/--
info: 'TopComb.IsEquivariantFibration.restrictSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.restrictSubgroup

#check EquivariantMap.apply_mem_fixedPoints
/--
info: 'EquivariantMap.apply_mem_fixedPoints' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.apply_mem_fixedPoints

#check TopComb.IsEquivariantFibration.isHurewiczFibration_fixedPoints
/--
info: 'TopComb.IsEquivariantFibration.isHurewiczFibration_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.isHurewiczFibration_fixedPoints

#check TopComb.IsLiftUpTo
/--
info: 'TopComb.IsLiftUpTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLiftUpTo

#check TopComb.LiftsAdvance
/--
info: 'TopComb.LiftsAdvance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiftsAdvance

#check TopComb.LiftsOver
/--
info: 'TopComb.LiftsOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiftsOver

#check TopComb.LiftsAdvance.of_eq
/--
info: 'TopComb.LiftsAdvance.of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiftsAdvance.of_eq

#check TopComb.LiftsAdvance.trans
/--
info: 'TopComb.LiftsAdvance.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiftsAdvance.trans

#check TopComb.LiftsOver.liftsAdvance
/--
info: 'TopComb.LiftsOver.liftsAdvance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LiftsOver.liftsAdvance

#check TopComb.liftsAdvance_of_segments
/--
info: 'TopComb.liftsAdvance_of_segments' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liftsAdvance_of_segments

#check TopComb.liftsAdvance_of_disjoint
/--
info: 'TopComb.liftsAdvance_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liftsAdvance_of_disjoint

#check TopComb.exists_lift_of_liftsOver
/--
info: 'TopComb.exists_lift_of_liftsOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_of_liftsOver

#check TopComb.IsEquivariantFibration.liftsOver
/--
info: 'TopComb.IsEquivariantFibration.liftsOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFibration.liftsOver

#check TopComb.isEquivariantFibration_of_partitionOfUnity
/--
info: 'TopComb.isEquivariantFibration_of_partitionOfUnity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_of_partitionOfUnity

#check TopComb.isEquivariantFibration_of_partitionOfUnity_of_compactSpace
/--
info: 'TopComb.isEquivariantFibration_of_partitionOfUnity_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_of_partitionOfUnity_of_compactSpace

#check TopComb.isEquivariantFibration_of_paracompactSpace
/--
info: 'TopComb.isEquivariantFibration_of_paracompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_of_paracompactSpace

#check TopComb.exists_partitionOfUnity_of_countable
/--
info: 'TopComb.exists_partitionOfUnity_of_countable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partitionOfUnity_of_countable

#check TopComb.exists_transport_of_diagonalSection
/--
info: 'TopComb.exists_transport_of_diagonalSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transport_of_diagonalSection

#check TopComb.exists_conj_equivariant_section
/--
info: 'TopComb.exists_conj_equivariant_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_conj_equivariant_section

#check TopComb.exists_diagonalSection_homogeneous
/--
info: 'TopComb.exists_diagonalSection_homogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diagonalSection_homogeneous

#check TopComb.exists_transport_homogeneous
/--
info: 'TopComb.exists_transport_homogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transport_homogeneous

#check TopComb.isEquivariantFibration_of_homogeneous
/--
info: 'TopComb.isEquivariantFibration_of_homogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_of_homogeneous

#check TopComb.homogeneousFiber
/--
info: 'TopComb.homogeneousFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousFiber

#check TopComb.mem_homogeneousFiber
/--
info: 'TopComb.mem_homogeneousFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_homogeneousFiber

#check TopComb.exists_extension_of_homogeneousFiber
/--
info: 'TopComb.exists_extension_of_homogeneousFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_homogeneousFiber

#check TopComb.isEquivariantFibration_of_homogeneousFiber
/--
info: 'TopComb.isEquivariantFibration_of_homogeneousFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_of_homogeneousFiber

#check TopComb.isEquivariantFibration_iff_homogeneousFiber
/--
info: 'TopComb.isEquivariantFibration_iff_homogeneousFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_iff_homogeneousFiber

#check TopComb.twistedCosetMap
/--
info: 'TopComb.twistedCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedCosetMap

#check TopComb.twistedCosetMap_mk
/--
info: 'TopComb.twistedCosetMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedCosetMap_mk

#check TopComb.orbitTypeCosetMap
/--
info: 'TopComb.orbitTypeCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeCosetMap

#check TopComb.orbitTypeCosetMap_smul
/--
info: 'TopComb.orbitTypeCosetMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeCosetMap_smul

#check TopComb.homogeneousFiber_orbitTypeCosetMap
/--
info: 'TopComb.homogeneousFiber_orbitTypeCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousFiber_orbitTypeCosetMap

#check TopComb.isEquivariantFibration_of_fixedSubMulAction
/--
info: 'TopComb.isEquivariantFibration_of_fixedSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_of_fixedSubMulAction

#check TopComb.isEquivariantFibration_iff_fixedSubMulAction
/--
info: 'TopComb.isEquivariantFibration_iff_fixedSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_iff_fixedSubMulAction

#check TopComb.equivariantOrbitMap
/--
info: 'TopComb.equivariantOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantOrbitMap

#check TopComb.isEquivariantFibration_orbitMap
/--
info: 'TopComb.isEquivariantFibration_orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFibration_orbitMap

#check TopComb.exists_cutoff_of_partitionOfUnity
/--
info: 'TopComb.exists_cutoff_of_partitionOfUnity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cutoff_of_partitionOfUnity

#check TopComb.IsEquivariantlyShrinkable
/--
info: 'TopComb.IsEquivariantlyShrinkable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantlyShrinkable

#check TopComb.ShrinksOver
/--
info: 'TopComb.ShrinksOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShrinksOver

#check TopComb.isEquivariantlyShrinkable_of_partitionOfUnity
/--
info: 'TopComb.isEquivariantlyShrinkable_of_partitionOfUnity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantlyShrinkable_of_partitionOfUnity

#check TopComb.EquivariantHomotopicOver
/--
info: 'TopComb.EquivariantHomotopicOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomotopicOver

#check TopComb.equivariantHomotopicOver_iff
/--
info: 'TopComb.equivariantHomotopicOver_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopicOver_iff

#check TopComb.EquivariantHomotopicOver.symm
/--
info: 'TopComb.EquivariantHomotopicOver.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomotopicOver.symm

#check TopComb.EquivariantHomotopicOver.trans
/--
info: 'TopComb.EquivariantHomotopicOver.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomotopicOver.trans

#check TopComb.EquivariantHomotopicOver.comp_left
/--
info: 'TopComb.EquivariantHomotopicOver.comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomotopicOver.comp_left

#check TopComb.EquivariantHomotopicOver.comp_right
/--
info: 'TopComb.EquivariantHomotopicOver.comp_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomotopicOver.comp_right

#check TopComb.IsEquivariantFiberHomotopyEquiv
/--
info: 'TopComb.IsEquivariantFiberHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFiberHomotopyEquiv

#check TopComb.equivariantRestrictOver
/--
info: 'TopComb.equivariantRestrictOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantRestrictOver

#check TopComb.coe_equivariantRestrictOver
/--
info: 'TopComb.coe_equivariantRestrictOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_equivariantRestrictOver

#check TopComb.fiberPathSub
/--
info: 'TopComb.fiberPathSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberPathSub

#check TopComb.mem_fiberPathSub
/--
info: 'TopComb.mem_fiberPathSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fiberPathSub

#check TopComb.fiberPathEnd
/--
info: 'TopComb.fiberPathEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberPathEnd

#check TopComb.fiberPathEnd_apply
/--
info: 'TopComb.fiberPathEnd_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberPathEnd_apply

#check TopComb.isEquivariantFiberHomotopyEquiv_of_shrinkable
/--
info: 'TopComb.isEquivariantFiberHomotopyEquiv_of_shrinkable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFiberHomotopyEquiv_of_shrinkable

#check TopComb.IsEquivariantFiberHomotopyEquiv.shrinkable
/--
info: 'TopComb.IsEquivariantFiberHomotopyEquiv.shrinkable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantFiberHomotopyEquiv.shrinkable

#check TopComb.isEquivariantFiberHomotopyEquiv_iff_shrinkable
/--
info: 'TopComb.isEquivariantFiberHomotopyEquiv_iff_shrinkable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFiberHomotopyEquiv_iff_shrinkable

#check TopComb.shrinksOver_fiberPathEnd
/--
info: 'TopComb.shrinksOver_fiberPathEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shrinksOver_fiberPathEnd

#check TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity
/--
info: 'TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity

#check TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity_of_compactSpace
/--
info: 'TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity_of_compactSpace
