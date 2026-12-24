module

import TopComb.EquivariantHomotopy.SuspensionLie.Excision
import TopComb.EquivariantHomotopy.SuspensionLie.LargeRepresentationExample
import TopComb.EquivariantHomotopy.SuspensionLie.LoopLifting
import TopComb.EquivariantHomotopy.SuspensionLie.PointedClasses
import TopComb.EquivariantHomotopy.SuspensionLie.PolyhedronLifts
import TopComb.EquivariantHomotopy.SuspensionLie.Stability
import TopComb.EquivariantHomotopy.SuspensionLie.StrataLifts
import TopComb.EquivariantHomotopy.SuspensionLie.StratumLifts
import TopComb.EquivariantHomotopy.SuspensionLie.StrictDiskLifting
import TopComb.EquivariantHomotopy.SuspensionLie.SuspensionTheorem

/-! The equivariant suspension theorem for compact Lie groups, with the lifting of equivariant maps
over the orbit types of a compact `G`-ENR, the stability of the suspension maps, the example of
`O(2)`, and excision for the homotopy groups indexed by representations; tom Dieck, *Transformation
Groups*, II.(2.9), (2.10) and Exercises 3, 8, 9 of II.(2.11). Each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check @TopComb.HasStrictDiskLifting
/--
info: 'TopComb.HasStrictDiskLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasStrictDiskLifting

#check @TopComb.HasStrictDiskLifting.exists_lift_pair
/--
info: 'TopComb.HasStrictDiskLifting.exists_lift_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasStrictDiskLifting.exists_lift_pair

#check @TopComb.isDiskPair_simplexFace
/--
info: 'TopComb.isDiskPair_simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDiskPair_simplexFace

#check @TopComb.pathEnd
/--
info: 'TopComb.pathEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathEnd

#check @TopComb.pathEnd_apply
/--
info: 'TopComb.pathEnd_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathEnd_apply

#check @TopComb.exists_liftingFunction_pathEnd
/--
info: 'TopComb.exists_liftingFunction_pathEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_liftingFunction_pathEnd

#check @TopComb.HasDiskLifting.hasStrictDiskLifting_pathEnd
/--
info: 'TopComb.HasDiskLifting.hasStrictDiskLifting_pathEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasDiskLifting.hasStrictDiskLifting_pathEnd

#check @TopComb.exists_extension_orbitsOver_insert
/--
info: 'TopComb.exists_extension_orbitsOver_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_orbitsOver_insert

#check @TopComb.exists_lift_orbitsOver
/--
info: 'TopComb.exists_lift_orbitsOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_orbitsOver

#check @TopComb.IsGENR.exists_lift_homotopic_over
/--
info: 'TopComb.IsGENR.exists_lift_homotopic_over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_lift_homotopic_over

#check @TopComb.exists_invariant_zeroSet
/--
info: 'TopComb.exists_invariant_zeroSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_zeroSet

#check @TopComb.IsGENR.exists_lift_near
/--
info: 'TopComb.IsGENR.exists_lift_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_lift_near

#check @TopComb.IsGENR.exists_lift_of_oneType
/--
info: 'TopComb.IsGENR.exists_lift_of_oneType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_lift_of_oneType

#check @TopComb.HasExtensionLifting
/--
info: 'TopComb.HasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasExtensionLifting

#check @TopComb.RelGCWComplex.hasExtensionLifting
/--
info: 'TopComb.RelGCWComplex.hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.hasExtensionLifting

#check @TopComb.IsGENR.exists_lift_step
/--
info: 'TopComb.IsGENR.exists_lift_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_lift_step

#check @TopComb.IsGENR.exists_lift_of_fibration
/--
info: 'TopComb.IsGENR.exists_lift_of_fibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_lift_of_fibration

#check @TopComb.IsGENR.hasExtensionLifting
/--
info: 'TopComb.IsGENR.hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.hasExtensionLifting

#check @TopComb.hasExtensionLifting_onePoint
/--
info: 'TopComb.hasExtensionLifting_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasExtensionLifting_onePoint

#check @TopComb.LoopRestriction.hasDiskLifting_restrictFixed_of_hasExtensionLifting
/--
info: 'TopComb.LoopRestriction.hasDiskLifting_restrictFixed_of_hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopRestriction.hasDiskLifting_restrictFixed_of_hasExtensionLifting

#check @TopComb.hasDiskLifting_loopMap_of_hasExtensionLifting
/--
info: 'TopComb.hasDiskLifting_loopMap_of_hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_loopMap_of_hasExtensionLifting

#check @TopComb.HasDiskLifting.of_fixedRestrict_univ
/--
info: 'TopComb.HasDiskLifting.of_fixedRestrict_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasDiskLifting.of_fixedRestrict_univ

#check @TopComb.isGENR_fixedPoints_onePoint
/--
info: 'TopComb.isGENR_fixedPoints_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_fixedPoints_onePoint

#check @TopComb.exists_vector_of_notMem_fixedPoints
/--
info: 'TopComb.exists_vector_of_notMem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_vector_of_notMem_fixedPoints

#check @TopComb.hasDiskLifting_restrictFixed_onePoint
/--
info: 'TopComb.hasDiskLifting_restrictFixed_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_restrictFixed_onePoint

#check @TopComb.hasDiskLifting_loopMap_onePoint
/--
info: 'TopComb.hasDiskLifting_loopMap_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_loopMap_onePoint

#check @TopComb.suspensionUnit
/--
info: 'TopComb.suspensionUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionUnit

#check @TopComb.suspensionUnit_smul
/--
info: 'TopComb.suspensionUnit_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionUnit_smul

#check @TopComb.repUnit_eq_suspensionUnit
/--
info: 'TopComb.repUnit_eq_suspensionUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repUnit_eq_suspensionUnit

#check @TopComb.isNConnected_fixedSetMap_of_restrictFixed
/--
info: 'TopComb.isNConnected_fixedSetMap_of_restrictFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_fixedSetMap_of_restrictFixed

#check @TopComb.isClosed_map_stabilizer
/--
info: 'TopComb.isClosed_map_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_map_stabilizer

#check @TopComb.weylDim_stabilizer_le_finrank
/--
info: 'TopComb.weylDim_stabilizer_le_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylDim_stabilizer_le_finrank

#check @TopComb.isNConnected_fixedSetMap_suspensionUnit
/--
info: 'TopComb.isNConnected_fixedSetMap_suspensionUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_fixedSetMap_suspensionUnit

#check @TopComb.isNuEquivalence_suspensionUnit_of_weylDim
/--
info: 'TopComb.isNuEquivalence_suspensionUnit_of_weylDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNuEquivalence_suspensionUnit_of_weylDim

#check @TopComb.isNuEquivalence_suspensionUnit
/--
info: 'TopComb.isNuEquivalence_suspensionUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNuEquivalence_suspensionUnit

#check @TopComb.surjective_pointedPostcomp_of_hasExtensionLifting
/--
info: 'TopComb.surjective_pointedPostcomp_of_hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pointedPostcomp_of_hasExtensionLifting

#check @TopComb.bijective_pointedPostcomp_of_hasExtensionLifting
/--
info: 'TopComb.bijective_pointedPostcomp_of_hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pointedPostcomp_of_hasExtensionLifting

#check @TopComb.HasExtensionLifting.of_homeomorph
/--
info: 'TopComb.HasExtensionLifting.of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasExtensionLifting.of_homeomorph

#check @TopComb.IsGENR.hasExtensionLifting_cylinder
/--
info: 'TopComb.IsGENR.hasExtensionLifting_cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.hasExtensionLifting_cylinder

#check @TopComb.hasExtensionLifting_cylinder_onePoint
/--
info: 'TopComb.hasExtensionLifting_cylinder_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasExtensionLifting_cylinder_onePoint

#check @TopComb.surjective_pointedPostcomp_onePoint
/--
info: 'TopComb.surjective_pointedPostcomp_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pointedPostcomp_onePoint

#check @TopComb.bijective_pointedPostcomp_onePoint
/--
info: 'TopComb.bijective_pointedPostcomp_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pointedPostcomp_onePoint

#check @TopComb.hasDiskLifting_fixedSetMap_id
/--
info: 'TopComb.hasDiskLifting_fixedSetMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_fixedSetMap_id

#check @TopComb.hasHomotopyExtensionProperty_fixedPoints_of_hasExtensionLifting
/--
info: 'TopComb.hasHomotopyExtensionProperty_fixedPoints_of_hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_fixedPoints_of_hasExtensionLifting

#check @TopComb.isGENR_of_forall_eq
/--
info: 'TopComb.isGENR_of_forall_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_of_forall_eq

#check @TopComb.IsGENR.hasHomotopyExtensionProperty_fixedPoints
/--
info: 'TopComb.IsGENR.hasHomotopyExtensionProperty_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.hasHomotopyExtensionProperty_fixedPoints

#check @TopComb.repSuspensionClasses_surjective_and_bijective_of_isNuEquivalence
/--
info: 'TopComb.repSuspensionClasses_surjective_and_bijective_of_isNuEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSuspensionClasses_surjective_and_bijective_of_isNuEquivalence

#check @TopComb.repSuspensionClasses_onePoint_surjective_and_bijective
/--
info: 'TopComb.repSuspensionClasses_onePoint_surjective_and_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSuspensionClasses_onePoint_surjective_and_bijective

#check @TopComb.suspensionUnitSuspension
/--
info: 'TopComb.suspensionUnitSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionUnitSuspension

#check @TopComb.isNuEquivalence_loopMap_suspensionUnitSuspension
/--
info: 'TopComb.isNuEquivalence_loopMap_suspensionUnitSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNuEquivalence_loopMap_suspensionUnitSuspension

#check @TopComb.repSuspensionClasses_repSuspension_eq
/--
info: 'TopComb.repSuspensionClasses_repSuspension_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSuspensionClasses_repSuspension_eq

#check @TopComb.repSuspensionClasses_stable_surjective_and_bijective
/--
info: 'TopComb.repSuspensionClasses_stable_surjective_and_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSuspensionClasses_stable_surjective_and_bijective

#check @TopComb.repSuspensionClasses_stable_onePoint
/--
info: 'TopComb.repSuspensionClasses_stable_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSuspensionClasses_stable_onePoint

#check @TopComb.LargeRep
/--
info: 'TopComb.LargeRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LargeRep

#check @TopComb.LargeRep.finrank_repFixed
/--
info: 'TopComb.LargeRep.finrank_repFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LargeRep.finrank_repFixed

#check @TopComb.LargeRep.lt_finrank
/--
info: 'TopComb.LargeRep.lt_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LargeRep.lt_finrank

#check @TopComb.LargeRep.add_finrank_lt
/--
info: 'TopComb.LargeRep.add_finrank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LargeRep.add_finrank_lt

#check @TopComb.bijective_repSuspensionClasses_of_linearMap
/--
info: 'TopComb.bijective_repSuspensionClasses_of_linearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_repSuspensionClasses_of_linearMap

#check @TopComb.bijective_repSuspensionClasses_multiple_lie
/--
info: 'TopComb.bijective_repSuspensionClasses_multiple_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_repSuspensionClasses_multiple_lie

#check @TopComb.restrictSphere_id_smash
/--
info: 'TopComb.restrictSphere_id_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictSphere_id_smash

#check @TopComb.sphereFixedDegree_id_smash_of_even
/--
info: 'TopComb.sphereFixedDegree_id_smash_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_id_smash_of_even

#check @TopComb.stabClasses_smashZeroClass
/--
info: 'TopComb.stabClasses_smashZeroClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabClasses_smashZeroClass

#check @TopComb.exists_not_bijective_repSuspensionClasses
/--
info: 'TopComb.exists_not_bijective_repSuspensionClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_not_bijective_repSuspensionClasses

#check @TopComb.OrthogonalTwo.exists_repFixed_dihedral_eq
/--
info: 'TopComb.OrthogonalTwo.exists_repFixed_dihedral_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.exists_repFixed_dihedral_eq

#check @TopComb.OrthogonalTwo.exists_not_bijective_repSuspensionClasses
/--
info: 'TopComb.OrthogonalTwo.exists_not_bijective_repSuspensionClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalTwo.exists_not_bijective_repSuspensionClasses

#check @TopComb.coneExcision_eq
/--
info: 'TopComb.coneExcision_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneExcision_eq

#check @TopComb.hasDiskLifting_pathExcision
/--
info: 'TopComb.hasDiskLifting_pathExcision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_pathExcision

#check @TopComb.surjective_coneClasses_excision_lie
/--
info: 'TopComb.surjective_coneClasses_excision_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_coneClasses_excision_lie

#check @TopComb.bijective_coneClasses_excision_lie
/--
info: 'TopComb.bijective_coneClasses_excision_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_coneClasses_excision_lie

#check @TopComb.RelRepHomotopyGroup.stabilizer_trivialRep_prod
/--
info: 'TopComb.RelRepHomotopyGroup.stabilizer_trivialRep_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.stabilizer_trivialRep_prod

#check @TopComb.RelRepHomotopyGroup.surjective_excision_lie
/--
info: 'TopComb.RelRepHomotopyGroup.surjective_excision_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.surjective_excision_lie

#check @TopComb.RelRepHomotopyGroup.bijective_excision_lie
/--
info: 'TopComb.RelRepHomotopyGroup.bijective_excision_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.bijective_excision_lie
