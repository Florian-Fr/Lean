module

import TopComb.EquivariantHomotopy.StableTheory.BlakersMassey
import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories
import TopComb.EquivariantHomotopy.StableTheory.InducedModules
import TopComb.EquivariantHomotopy.StableTheory.InducedUnstable

/-! The main results of `TopComb/EquivariantHomotopy/StableTheory/`: each `#print axioms` is guarded
to list only Lean's three standard axioms. -/

#check TopComb.StableClasses.instAddCommGroup
/--
info: 'TopComb.StableClasses.instAddCommGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.instAddCommGroup

#check TopComb.stab_add
/--
info: 'TopComb.stab_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stab_add

#check TopComb.stableClass_add
/--
info: 'TopComb.stableClass_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClass_add

#check TopComb.StableClasses.mapHom
/--
info: 'TopComb.StableClasses.mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.mapHom

#check TopComb.StableClasses.suspendEquiv
/--
info: 'TopComb.StableClasses.suspendEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.suspendEquiv

#check TopComb.gradedSuspendRightHom
/--
info: 'TopComb.gradedSuspendRightHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedSuspendRightHom

#check TopComb.gradedSuspendLeftHom
/--
info: 'TopComb.gradedSuspendLeftHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedSuspendLeftHom

#check TopComb.gradedMapHom
/--
info: 'TopComb.gradedMapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedMapHom

#check TopComb.graded_exact_right
/--
info: 'TopComb.graded_exact_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graded_exact_right

#check TopComb.graded_exact_left
/--
info: 'TopComb.graded_exact_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graded_exact_left

#check TopComb.UnstableHomologyTheory
/--
info: 'TopComb.UnstableHomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory

#check TopComb.UnstableCohomologyTheory
/--
info: 'TopComb.UnstableCohomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableCohomologyTheory

#check TopComb.StableHomologyTheory
/--
info: 'TopComb.StableHomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory

#check TopComb.StableHomologyTheory.unstable
/--
info: 'TopComb.StableHomologyTheory.unstable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.unstable

#check TopComb.StableHomologyTheory.Transformation
/--
info: 'TopComb.StableHomologyTheory.Transformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Transformation

#check TopComb.stableHomotopyHomology
/--
info: 'TopComb.stableHomotopyHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyHomology

#check TopComb.stableHomotopyCohomology
/--
info: 'TopComb.stableHomotopyCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyCohomology

#check TopComb.exists_restricted_summand
/--
info: 'TopComb.exists_restricted_summand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_restricted_summand

#check TopComb.bijective_inducedRep
/--
info: 'TopComb.bijective_inducedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_inducedRep

#check TopComb.StableClasses.inducedEquiv
/--
info: 'TopComb.StableClasses.inducedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.inducedEquiv

#check TopComb.StableClasses.inducedEquiv_map
/--
info: 'TopComb.StableClasses.inducedEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.inducedEquiv_map

#check TopComb.CollapseMap.transfer
/--
info: 'TopComb.CollapseMap.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseMap.transfer

#check TopComb.orbitCollapse_homotopic
/--
info: 'TopComb.orbitCollapse_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitCollapse_homotopic

#check TopComb.inducedProjection
/--
info: 'TopComb.inducedProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedProjection

#check TopComb.StableClasses.projectedEquiv
/--
info: 'TopComb.StableClasses.projectedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.projectedEquiv

#check TopComb.StableClasses.projectedEquiv_map
/--
info: 'TopComb.StableClasses.projectedEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.projectedEquiv_map

#check TopComb.StableClasses.wirthmuller
/--
info: 'TopComb.StableClasses.wirthmuller' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.wirthmuller

#check TopComb.StableClasses.wirthmullerEquiv
/--
info: 'TopComb.StableClasses.wirthmullerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.wirthmullerEquiv

#check TopComb.StableClasses.wirthmuller_map
/--
info: 'TopComb.StableClasses.wirthmuller_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.wirthmuller_map

#check TopComb.exists_isLargeRep
/--
info: 'TopComb.exists_isLargeRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLargeRep

#check TopComb.bijective_stableClass_of_isLargeRep
/--
info: 'TopComb.bijective_stableClass_of_isLargeRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_stableClass_of_isLargeRep

#check TopComb.bijective_projectedRep_of_isLargeRep
/--
info: 'TopComb.bijective_projectedRep_of_isLargeRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_projectedRep_of_isLargeRep

#check TopComb.bijective_coinducedClasses
/--
info: 'TopComb.bijective_coinducedClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_coinducedClasses

#check TopComb.inducedToCoinduced
/--
info: 'TopComb.inducedToCoinduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToCoinduced

#check TopComb.bijective_postcomp_inducedToCoinduced
/--
info: 'TopComb.bijective_postcomp_inducedToCoinduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_postcomp_inducedToCoinduced

#check TopComb.isNConnected_subtypeVal_of_cover
/--
info: 'TopComb.isNConnected_subtypeVal_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_subtypeVal_of_cover

#check TopComb.DoubleCylinder.hasDiskLifting_inr
/--
info: 'TopComb.DoubleCylinder.hasDiskLifting_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleCylinder.hasDiskLifting_inr

#check TopComb.isNConnected_adjunctionSpace_inr
/--
info: 'TopComb.isNConnected_adjunctionSpace_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_adjunctionSpace_inr
