module

import TopComb.EquivariantHomotopy.StablePairs.PairTheory
import TopComb.PeriodicCupProducts.ClassifyingSpace
import TopComb.FreeCyclicOrbits.FreeOrbitPairs

/-!
# Stable groups of pairs, periodicity generators and free orbits: axiom audit

The main definitions and theorems of the directories
`TopComb/EquivariantHomotopy/StablePairs`, `TopComb/PeriodicCupProducts` and
`TopComb/FreeCyclicOrbits`. Each `#print axioms` is guarded to list only Lean's three standard
axioms.
-/

#check @TopComb.StablePairs.Whisker
/--
info: 'TopComb.StablePairs.Whisker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.Whisker

#check @TopComb.StablePairs.Whisker.nonempty
/--
info: 'TopComb.StablePairs.Whisker.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.Whisker.nonempty

#check @TopComb.StablePairs.SmashCone
/--
info: 'TopComb.StablePairs.SmashCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.SmashCone

#check @TopComb.StablePairs.push
/--
info: 'TopComb.StablePairs.push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.push

#check @TopComb.StablePairs.continuousOn_push
/--
info: 'TopComb.StablePairs.continuousOn_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.continuousOn_push

#check @TopComb.StablePairs.exists_invariant_urysohn
/--
info: 'TopComb.StablePairs.exists_invariant_urysohn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.exists_invariant_urysohn

#check @TopComb.StablePairs.Adapted
/--
info: 'TopComb.StablePairs.Adapted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.Adapted

#check @TopComb.StablePairs.continuous_push
/--
info: 'TopComb.StablePairs.continuous_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.continuous_push

#check @TopComb.StablePairs.inclCone
/--
info: 'TopComb.StablePairs.inclCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.inclCone

#check @TopComb.StablePairs.homotopic_selfPush
/--
info: 'TopComb.StablePairs.homotopic_selfPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.homotopic_selfPush

#check @TopComb.StablePairs.exists_adapted
/--
info: 'TopComb.StablePairs.exists_adapted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.exists_adapted

#check @TopComb.StablePairs.exists_homotopic_comp
/--
info: 'TopComb.StablePairs.exists_homotopic_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.exists_homotopic_comp

#check @TopComb.StablePairs.homotopic_of_comp
/--
info: 'TopComb.StablePairs.homotopic_of_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.homotopic_of_comp

#check @TopComb.StablePairs.IsCompBijective
/--
info: 'TopComb.StablePairs.IsCompBijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.IsCompBijective

#check @TopComb.StablePairs.bijective_stableClasses_map
/--
info: 'TopComb.StablePairs.bijective_stableClasses_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.bijective_stableClasses_map

#check @TopComb.StablePairs.isCompBijective_inclCone
/--
info: 'TopComb.StablePairs.isCompBijective_inclCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.isCompBijective_inclCone

#check @TopComb.StablePairs.bijective_classesMap
/--
info: 'TopComb.StablePairs.bijective_classesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.bijective_classesMap

#check @TopComb.StablePairs.bijective_stableHomotopyHomology
/--
info: 'TopComb.StablePairs.bijective_stableHomotopyHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.bijective_stableHomotopyHomology

#check @TopComb.StablePairs.isAdditive_stableHomotopyHomology
/--
info: 'TopComb.StablePairs.isAdditive_stableHomotopyHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.isAdditive_stableHomotopyHomology

#check @TopComb.UnstableHomologyTheory.IsConeExcisive
/--
info: 'TopComb.UnstableHomologyTheory.IsConeExcisive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.IsConeExcisive

#check @TopComb.UnstableHomologyTheory.pairSpaceEquiv
/--
info: 'TopComb.UnstableHomologyTheory.pairSpaceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.pairSpaceEquiv

#check @TopComb.UnstableHomologyTheory.pairSpaceEquiv_naturality
/--
info: 'TopComb.UnstableHomologyTheory.pairSpaceEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.pairSpaceEquiv_naturality

#check @TopComb.UnstableHomologyTheory.pairBoundary
/--
info: 'TopComb.UnstableHomologyTheory.pairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.pairBoundary

#check @TopComb.UnstableHomologyTheory.pairBoundary_naturality
/--
info: 'TopComb.UnstableHomologyTheory.pairBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.pairBoundary_naturality

#check @TopComb.UnstableHomologyTheory.pairTheory
/--
info: 'TopComb.UnstableHomologyTheory.pairTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.pairTheory

#check @TopComb.UnstableHomologyTheory.pairQuotEquiv
/--
info: 'TopComb.UnstableHomologyTheory.pairQuotEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.pairQuotEquiv

#check @TopComb.UnstableHomologyTheory.pairQuotEquiv_naturality
/--
info: 'TopComb.UnstableHomologyTheory.pairQuotEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.pairQuotEquiv_naturality

#check @TopComb.UnstableHomologyTheory.isAdditive_pairTheory
/--
info: 'TopComb.UnstableHomologyTheory.isAdditive_pairTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.isAdditive_pairTheory

#check @TopComb.UnstableHomologyTheory.Transformation.pairHom
/--
info: 'TopComb.UnstableHomologyTheory.Transformation.pairHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.Transformation.pairHom

#check @TopComb.isConeExcisive_stableHomotopyHomology
/--
info: 'TopComb.isConeExcisive_stableHomotopyHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConeExcisive_stableHomotopyHomology

#check @TopComb.stablePairTheory
/--
info: 'TopComb.stablePairTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stablePairTheory

#check @TopComb.isAdditive_stablePairTheory
/--
info: 'TopComb.isAdditive_stablePairTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_stablePairTheory

#check @TopComb.PeriodicCup.cochainCup
/--
info: 'TopComb.PeriodicCup.cochainCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.cochainCup

#check @TopComb.PeriodicCup.cochainCup_naturality
/--
info: 'TopComb.PeriodicCup.cochainCup_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.cochainCup_naturality

#check @TopComb.PeriodicCup.cup
/--
info: 'TopComb.PeriodicCup.cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.cup

#check @TopComb.PeriodicCup.under_cup
/--
info: 'TopComb.PeriodicCup.under_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.under_cup

#check @TopComb.PeriodicCup.cup_comp
/--
info: 'TopComb.PeriodicCup.cup_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.cup_comp

#check @TopComb.PeriodicCup.d_cup
/--
info: 'TopComb.PeriodicCup.d_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.d_cup

#check @TopComb.PeriodicCup.cup_augment
/--
info: 'TopComb.PeriodicCup.cup_augment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.cup_augment

#check @TopComb.PeriodicCup.Shifts
/--
info: 'TopComb.PeriodicCup.Shifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.Shifts

#check @TopComb.PeriodicCup.Shifts.connect
/--
info: 'TopComb.PeriodicCup.Shifts.connect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.Shifts.connect

#check @TopComb.PeriodicCup.shifts_cycle
/--
info: 'TopComb.PeriodicCup.shifts_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.shifts_cycle

#check @TopComb.PeriodicCup.shifts_topCocycle
/--
info: 'TopComb.PeriodicCup.shifts_topCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.shifts_topCocycle

#check @TopComb.PeriodicCup.cup_cls
/--
info: 'TopComb.PeriodicCup.cup_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.cup_cls

#check @TopComb.PeriodicCup.toTate
/--
info: 'TopComb.PeriodicCup.toTate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.toTate

#check @TopComb.PeriodicCup.bijective_toTate
/--
info: 'TopComb.PeriodicCup.bijective_toTate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.bijective_toTate

#check @TopComb.PeriodicCup.toTate_toBase
/--
info: 'TopComb.PeriodicCup.toTate_toBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.toTate_toBase

#check @TopComb.PeriodicCup.d_eq_zero
/--
info: 'TopComb.PeriodicCup.d_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.d_eq_zero

#check @TopComb.PeriodicCup.toTate_cls
/--
info: 'TopComb.PeriodicCup.toTate_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.toTate_cls

#check @TopComb.PeriodicCup.bijective_cup_right
/--
info: 'TopComb.PeriodicCup.bijective_cup_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.bijective_cup_right

#check @TopComb.PeriodicCup.bijective_cup_left
/--
info: 'TopComb.PeriodicCup.bijective_cup_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicCup.bijective_cup_left

#check @TopComb.FreeOrbits.wandering_of_finite
/--
info: 'TopComb.FreeOrbits.wandering_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.wandering_of_finite

#check @TopComb.FreeOrbits.Wandering.isQuotientCoveringMap
/--
info: 'TopComb.FreeOrbits.Wandering.isQuotientCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.Wandering.isQuotientCoveringMap

#check @TopComb.FreeOrbits.isQuotientCoveringMap_subProj
/--
info: 'TopComb.FreeOrbits.isQuotientCoveringMap_subProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.isQuotientCoveringMap_subProj

#check @TopComb.FreeOrbits.orbitProj
/--
info: 'TopComb.FreeOrbits.orbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.orbitProj

#check @TopComb.FreeOrbits.orbitProj_mk
/--
info: 'TopComb.FreeOrbits.orbitProj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.orbitProj_mk

#check @TopComb.FreeOrbits.isIso_of_isWeakHomotopyEquivalence
/--
info: 'TopComb.FreeOrbits.isIso_of_isWeakHomotopyEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.isIso_of_isWeakHomotopyEquivalence

#check @TopComb.FreeOrbits.bijective_orbitProj
/--
info: 'TopComb.FreeOrbits.bijective_orbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.bijective_orbitProj

#check @TopComb.FreeOrbits.bijective_quotientProj
/--
info: 'TopComb.FreeOrbits.bijective_quotientProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.bijective_quotientProj

#check @TopComb.FreeOrbits.bijective_orbitProj_prodLeft
/--
info: 'TopComb.FreeOrbits.bijective_orbitProj_prodLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeOrbits.bijective_orbitProj_prodLeft
