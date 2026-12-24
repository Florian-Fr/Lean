module

import TopComb.EquivariantHomotopy.Stable.Graded
import TopComb.EquivariantHomotopy.Suspension.Multiples

/-! The main declarations of the suspension theorems in `TopComb/EquivariantHomotopy/Suspension`
and of the stable homotopy sets in `TopComb/EquivariantHomotopy/Stable`: each `#print axioms` is
guarded to list only Lean's three standard axioms. -/

#check TopComb.hurewiczIndex
/--
info: 'TopComb.hurewiczIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hurewiczIndex

#check TopComb.le_hurewiczIndex_iff
/--
info: 'TopComb.le_hurewiczIndex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_hurewiczIndex_iff

#check TopComb.RepLoopSuspension
/--
info: 'TopComb.RepLoopSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepLoopSuspension

#check TopComb.repUnit
/--
info: 'TopComb.repUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repUnit

#check TopComb.isNConnected_fixedSetMap_repUnit
/--
info: 'TopComb.isNConnected_fixedSetMap_repUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_fixedSetMap_repUnit

#check TopComb.isNuEquivalence_repUnit
/--
info: 'TopComb.isNuEquivalence_repUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNuEquivalence_repUnit

#check TopComb.RepSuspension
/--
info: 'TopComb.RepSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSuspension

#check TopComb.exists_isRelSmash
/--
info: 'TopComb.exists_isRelSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isRelSmash

#check TopComb.IsRelSmash.piVanishBelow
/--
info: 'TopComb.IsRelSmash.piVanishBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelSmash.piVanishBelow

#check TopComb.IsRelSmash.isNConnected_adj
/--
info: 'TopComb.IsRelSmash.isNConnected_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelSmash.isNConnected_adj

#check TopComb.hasDiskLifting_loopMap
/--
info: 'TopComb.hasDiskLifting_loopMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_loopMap

#check TopComb.LoopRestriction.hasDiskLifting_restrictFixed
/--
info: 'TopComb.LoopRestriction.hasDiskLifting_restrictFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LoopRestriction.hasDiskLifting_restrictFixed

#check TopComb.bijective_repSuspensionClasses_multiple
/--
info: 'TopComb.bijective_repSuspensionClasses_multiple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_repSuspensionClasses_multiple

#check TopComb.RelGCWComplex.surjective_pointedPostcomp
/--
info: 'TopComb.RelGCWComplex.surjective_pointedPostcomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.surjective_pointedPostcomp

#check TopComb.RelGCWComplex.bijective_pointedPostcomp
/--
info: 'TopComb.RelGCWComplex.bijective_pointedPostcomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.bijective_pointedPostcomp

#check TopComb.repFixed
/--
info: 'TopComb.repFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repFixed

#check TopComb.RepSphere.exists_relGCWComplex
/--
info: 'TopComb.RepSphere.exists_relGCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_relGCWComplex

#check TopComb.RepSphere.exists_relGCWComplex_onePoint
/--
info: 'TopComb.RepSphere.exists_relGCWComplex_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_relGCWComplex_onePoint

#check TopComb.RepSphere.exists_pointedGCWComplex_onePoint
/--
info: 'TopComb.RepSphere.exists_pointedGCWComplex_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_pointedGCWComplex_onePoint

#check TopComb.PointedMaps
/--
info: 'TopComb.PointedMaps' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedMaps

#check TopComb.smashMap
/--
info: 'TopComb.smashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashMap

#check TopComb.smashClasses
/--
info: 'TopComb.smashClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashClasses

#check TopComb.smashAdjEquiv
/--
info: 'TopComb.smashAdjEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashAdjEquiv

#check TopComb.smashAdjClasses
/--
info: 'TopComb.smashAdjClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashAdjClasses

#check TopComb.smashUnit
/--
info: 'TopComb.smashUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashUnit

#check TopComb.pointedPostcomp
/--
info: 'TopComb.pointedPostcomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedPostcomp

#check TopComb.isNuEquivalence_loopMap_repUnitSuspension
/--
info: 'TopComb.isNuEquivalence_loopMap_repUnitSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNuEquivalence_loopMap_repUnitSuspension

#check TopComb.repSuspensionClasses_repSuspension_surjective_and_bijective
/--
info: 'TopComb.repSuspensionClasses_repSuspension_surjective_and_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSuspensionClasses_repSuspension_surjective_and_bijective

#check TopComb.MultipleRegular
/--
info: 'TopComb.MultipleRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultipleRegular

#check TopComb.MultipleRegular.lt_finrank
/--
info: 'TopComb.MultipleRegular.lt_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultipleRegular.lt_finrank

#check TopComb.MultipleRegular.add_finrank_lt
/--
info: 'TopComb.MultipleRegular.add_finrank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultipleRegular.add_finrank_lt

#check TopComb.RelGCWComplex.hasHomotopyExtensionProperty_fixedPoints
/--
info: 'TopComb.RelGCWComplex.hasHomotopyExtensionProperty_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.hasHomotopyExtensionProperty_fixedPoints

#check TopComb.repSuspensionClasses
/--
info: 'TopComb.repSuspensionClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSuspensionClasses

#check TopComb.repSuspensionClasses_surjective_and_bijective
/--
info: 'TopComb.repSuspensionClasses_surjective_and_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSuspensionClasses_surjective_and_bijective

#check TopComb.GradedStableClasses
/--
info: 'TopComb.GradedStableClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClasses

#check TopComb.gradedSuspendRight
/--
info: 'TopComb.gradedSuspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedSuspendRight

#check TopComb.gradedSuspendLeft
/--
info: 'TopComb.gradedSuspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedSuspendLeft

#check TopComb.stabClasses_stabClasses
/--
info: 'TopComb.stabClasses_stabClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabClasses_stabClasses

#check TopComb.stabClasses_eq_of_path
/--
info: 'TopComb.stabClasses_eq_of_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabClasses_eq_of_path

#check TopComb.stabClasses_eq_of_complex
/--
info: 'TopComb.stabClasses_eq_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabClasses_eq_of_complex

#check TopComb.sphereSumHomeomorph
/--
info: 'TopComb.sphereSumHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSumHomeomorph

#check TopComb.stabClasses
/--
info: 'TopComb.stabClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabClasses

#check TopComb.ComplexModule
/--
info: 'TopComb.ComplexModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexModule

#check TopComb.exists_complexModule
/--
info: 'TopComb.exists_complexModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complexModule

#check TopComb.StabRel
/--
info: 'TopComb.StabRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StabRel

#check TopComb.StableClasses
/--
info: 'TopComb.StableClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses

#check TopComb.stableClass
/--
info: 'TopComb.stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClass

#check TopComb.stableClass_eq_iff
/--
info: 'TopComb.stableClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClass_eq_iff

#check TopComb.StableClasses.lift
/--
info: 'TopComb.StableClasses.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.lift

#check TopComb.StableClasses.map
/--
info: 'TopComb.StableClasses.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map

#check TopComb.StableClasses.suspend
/--
info: 'TopComb.StableClasses.suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.suspend

#check TopComb.suspendRep_suspendRep
/--
info: 'TopComb.suspendRep_suspendRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendRep_suspendRep

#check TopComb.StableClasses.bijective_suspend
/--
info: 'TopComb.StableClasses.bijective_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.bijective_suspend
