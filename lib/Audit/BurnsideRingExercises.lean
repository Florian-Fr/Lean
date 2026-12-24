module

import TopComb.BurnsideRing.Exercises.LocalRings
import TopComb.BurnsideRing.Exercises.EulerClasses
import TopComb.BurnsideRing.Exercises.CyclicRepresentations
import TopComb.BurnsideRing.Exercises.CyclicSubgroups
import TopComb.BurnsideRing.Exercises.MackeySplitting
import TopComb.BurnsideRing.Exercises.InducedBundles
import TopComb.BurnsideRing.Exercises.CyclicFixedPoints
import TopComb.BurnsideRing.Exercises.BundleTransfers
import TopComb.GroupTheory.RotationGroup.Basic
import TopComb.GroupTheory.RotationGroup.Poles
import TopComb.GroupTheory.RotationGroup.PoleTypes
import TopComb.GroupTheory.RotationGroup.AxisPosition
import TopComb.GroupTheory.RotationGroup.StandardPositions
import TopComb.GroupTheory.RotationGroup.Normalizers
import TopComb.GroupTheory.RotationGroup.FixedDimensions
import TopComb.Mackey.GlobalBisets
import TopComb.Mackey.GlobalBurnside
import TopComb.Mackey.GlobalCategory
import TopComb.EquivariantRetracts.Pullback
import TopComb.GroupTheory.PerfectSubgroups
import TopComb.LieGroups.Finiteness.PerfectSubgroups

/-! Axiom checks for the exercises on Burnside rings, rotation groups, global Mackey functors,
pullbacks of `G`-ENRs and perfect subgroups -/

#check @TopComb.BurnsideRing.markLinear
/--
info: 'TopComb.BurnsideRing.markLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.markLinear

#check @TopComb.BurnsideRing.bijective_map_markLinear
/--
info: 'TopComb.BurnsideRing.bijective_map_markLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_map_markLinear

#check @TopComb.BurnsideRing.isLocalization_mark
/--
info: 'TopComb.BurnsideRing.isLocalization_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalization_mark

#check @TopComb.BurnsideRing.blockIdempotent_mem_map_familyIdeal
/--
info: 'TopComb.BurnsideRing.blockIdempotent_mem_map_familyIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.blockIdempotent_mem_map_familyIdeal

#check @TopComb.BurnsideRing.primeIdeal_eq_bot_of_isPGroup
/--
info: 'TopComb.BurnsideRing.primeIdeal_eq_bot_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeIdeal_eq_bot_of_isPGroup

#check @TopComb.BurnsideRing.isLocalRing_pLocal
/--
info: 'TopComb.BurnsideRing.isLocalRing_pLocal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalRing_pLocal

#check @TopComb.BurnsideRing.isLocalRing_pLocal_iff
/--
info: 'TopComb.BurnsideRing.isLocalRing_pLocal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalRing_pLocal_iff

#check @TopComb.ExteriorCharacters.FixedPointFree
/--
info: 'TopComb.ExteriorCharacters.FixedPointFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.FixedPointFree

#check @TopComb.ExteriorCharacters.eulerSubmonoid
/--
info: 'TopComb.ExteriorCharacters.eulerSubmonoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.eulerSubmonoid

#check @TopComb.ExteriorCharacters.exists_euler_vanishing
/--
info: 'TopComb.ExteriorCharacters.exists_euler_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.exists_euler_vanishing

#check @TopComb.ExteriorCharacters.nontrivial_localization_eulerSubmonoid_iff
/--
info: 'TopComb.ExteriorCharacters.nontrivial_localization_eulerSubmonoid_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.nontrivial_localization_eulerSubmonoid_iff

#check @TopComb.ExteriorCharacters.rootRing
/--
info: 'TopComb.ExteriorCharacters.rootRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.rootRing

#check @TopComb.ExteriorCharacters.isLocalization_rootRing
/--
info: 'TopComb.ExteriorCharacters.isLocalization_rootRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.isLocalization_rootRing

#check @TopComb.ExteriorCharacters.lineClass
/--
info: 'TopComb.ExteriorCharacters.lineClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.lineClass

#check @TopComb.ExteriorCharacters.standardClass
/--
info: 'TopComb.ExteriorCharacters.standardClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.standardClass

#check @TopComb.ExteriorCharacters.surjective_polynomialToRepRing
/--
info: 'TopComb.ExteriorCharacters.surjective_polynomialToRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.surjective_polynomialToRepRing

#check @TopComb.ExteriorCharacters.ker_polynomialToRepRing
/--
info: 'TopComb.ExteriorCharacters.ker_polynomialToRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.ker_polynomialToRepRing

#check @TopComb.ExteriorCharacters.cyclicRepRingEquiv
/--
info: 'TopComb.ExteriorCharacters.cyclicRepRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.cyclicRepRingEquiv

#check @TopComb.ExteriorCharacters.cyclicRepRingEquiv_X
/--
info: 'TopComb.ExteriorCharacters.cyclicRepRingEquiv_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.cyclicRepRingEquiv_X

#check @TopComb.ExteriorCharacters.range_atElement
/--
info: 'TopComb.ExteriorCharacters.range_atElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.range_atElement

#check @TopComb.ExteriorCharacters.reducedRegularEuler
/--
info: 'TopComb.ExteriorCharacters.reducedRegularEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.reducedRegularEuler

#check @TopComb.ExteriorCharacters.exists_mul_eq_pow_card
/--
info: 'TopComb.ExteriorCharacters.exists_mul_eq_pow_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.exists_mul_eq_pow_card

#check @TopComb.ExteriorCharacters.isLocalization_eulerSubmonoid
/--
info: 'TopComb.ExteriorCharacters.isLocalization_eulerSubmonoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.isLocalization_eulerSubmonoid

#check @TopComb.ExteriorCharacters.burnsideToRepRing
/--
info: 'TopComb.ExteriorCharacters.burnsideToRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.burnsideToRepRing

#check @TopComb.ExteriorCharacters.isLocalization_primeIdeal
/--
info: 'TopComb.ExteriorCharacters.isLocalization_primeIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.isLocalization_primeIdeal

#check @TopComb.ExteriorCharacters.isLocalization_primeIdeal_iff
/--
info: 'TopComb.ExteriorCharacters.isLocalization_primeIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.isLocalization_primeIdeal_iff

#check @TopComb.ExteriorCharacters.conjRepRing
/--
info: 'TopComb.ExteriorCharacters.conjRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.conjRepRing

#check @TopComb.ExteriorCharacters.character_conjRepRing
/--
info: 'TopComb.ExteriorCharacters.character_conjRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.character_conjRepRing

#check @TopComb.ExteriorCharacters.exists_ringEquiv_rootRing
/--
info: 'TopComb.ExteriorCharacters.exists_ringEquiv_rootRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.exists_ringEquiv_rootRing

#check @TopComb.ExteriorCharacters.character_conjRepRing_iff
/--
info: 'TopComb.ExteriorCharacters.character_conjRepRing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.character_conjRepRing_iff

#check @TopComb.MackeyFunctor.properPart
/--
info: 'TopComb.MackeyFunctor.properPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.properPart

#check @TopComb.MackeyFunctor.stablePart
/--
info: 'TopComb.MackeyFunctor.stablePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.stablePart

#check @TopComb.MackeyFunctor.toStablePart
/--
info: 'TopComb.MackeyFunctor.toStablePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.toStablePart

#check @TopComb.MackeyFunctor.IsCardInvertible
/--
info: 'TopComb.MackeyFunctor.IsCardInvertible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.IsCardInvertible

#check @TopComb.MackeyFunctor.smul_sub_mark_smul_mem
/--
info: 'TopComb.MackeyFunctor.smul_sub_mark_smul_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.smul_sub_mark_smul_mem

#check @TopComb.MackeyFunctor.bijective_toStablePart
/--
info: 'TopComb.MackeyFunctor.bijective_toStablePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.bijective_toStablePart

#check @TopComb.MackeyFunctor.splittingEquiv
/--
info: 'TopComb.MackeyFunctor.splittingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.splittingEquiv

#check @TopComb.MackeyFunctor.stableMap
/--
info: 'TopComb.MackeyFunctor.stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.stableMap

#check @TopComb.MackeyFunctor.splittingEquiv_naturality
/--
info: 'TopComb.MackeyFunctor.splittingEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.splittingEquiv_naturality

#check @TopComb.BurnsideRing.exists_bundle_character
/--
info: 'TopComb.BurnsideRing.exists_bundle_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_bundle_character

#check @TopComb.BurnsideRing.exists_discreteK_character
/--
info: 'TopComb.BurnsideRing.exists_discreteK_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_discreteK_character

#check @TopComb.BurnsideRing.character_fibreK_smul
/--
info: 'TopComb.BurnsideRing.character_fibreK_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.character_fibreK_smul

#check @TopComb.ExteriorCharacters.cyclicFunctions
/--
info: 'TopComb.ExteriorCharacters.cyclicFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.cyclicFunctions

#check @TopComb.ExteriorCharacters.injective_cyclicRestriction
/--
info: 'TopComb.ExteriorCharacters.injective_cyclicRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.injective_cyclicRestriction

#check @TopComb.ExteriorCharacters.exists_cyclicRestriction_eq
/--
info: 'TopComb.ExteriorCharacters.exists_cyclicRestriction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.exists_cyclicRestriction_eq

#check @TopComb.ExteriorCharacters.bijective_localizedCyclicRestriction
/--
info: 'TopComb.ExteriorCharacters.bijective_localizedCyclicRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.bijective_localizedCyclicRestriction

#check @TopComb.ExteriorCharacters.cyclicSplitting
/--
info: 'TopComb.ExteriorCharacters.cyclicSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.cyclicSplitting

#check @TopComb.ExteriorCharacters.not_nonempty_addEquiv_cyclicFunctions
/--
info: 'TopComb.ExteriorCharacters.not_nonempty_addEquiv_cyclicFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorCharacters.not_nonempty_addEquiv_cyclicFunctions

#check @TopComb.BurnsideRing.pushBundle
/--
info: 'TopComb.BurnsideRing.pushBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushBundle

#check @TopComb.BurnsideRing.transferK
/--
info: 'TopComb.BurnsideRing.transferK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.transferK

#check @TopComb.BurnsideRing.transferK_bundleClass
/--
info: 'TopComb.BurnsideRing.transferK_bundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.transferK_bundleClass

#check @TopComb.BurnsideRing.sndMap
/--
info: 'TopComb.BurnsideRing.sndMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sndMap

#check @TopComb.BurnsideRing.transferK_pullK
/--
info: 'TopComb.BurnsideRing.transferK_pullK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.transferK_pullK

#check @TopComb.BurnsideRing.eq_smul_of_transfer
/--
info: 'TopComb.BurnsideRing.eq_smul_of_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eq_smul_of_transfer

#check @TopComb.RotationGroup.SO3
/--
info: 'TopComb.RotationGroup.SO3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.SO3

#check @TopComb.RotationGroup.eq_one_of_fixed
/--
info: 'TopComb.RotationGroup.eq_one_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.eq_one_of_fixed

#check @TopComb.RotationGroup.rotation
/--
info: 'TopComb.RotationGroup.rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.rotation

#check @TopComb.RotationGroup.flip
/--
info: 'TopComb.RotationGroup.flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.flip

#check @TopComb.RotationGroup.axisRotations
/--
info: 'TopComb.RotationGroup.axisRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.axisRotations

#check @TopComb.RotationGroup.axisSymmetries
/--
info: 'TopComb.RotationGroup.axisSymmetries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.axisSymmetries

#check @TopComb.RotationGroup.cyclicRotations
/--
info: 'TopComb.RotationGroup.cyclicRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.cyclicRotations

#check @TopComb.RotationGroup.dihedralRotations
/--
info: 'TopComb.RotationGroup.dihedralRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.dihedralRotations

#check @TopComb.RotationGroup.setRotations
/--
info: 'TopComb.RotationGroup.setRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.setRotations

#check @TopComb.RotationGroup.exists_rotation
/--
info: 'TopComb.RotationGroup.exists_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_rotation

#check @TopComb.RotationGroup.exists_unit_fixed
/--
info: 'TopComb.RotationGroup.exists_unit_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_unit_fixed

#check @TopComb.RotationGroup.Pole
/--
info: 'TopComb.RotationGroup.Pole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.Pole

#check @TopComb.RotationGroup.poleOrder
/--
info: 'TopComb.RotationGroup.poleOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.poleOrder

#check @TopComb.RotationGroup.sum_poles
/--
info: 'TopComb.RotationGroup.sum_poles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.sum_poles

#check @TopComb.RotationGroup.sum_orbits
/--
info: 'TopComb.RotationGroup.sum_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.sum_orbits

#check @TopComb.RotationGroup.sum_orbits_one_sub_inv
/--
info: 'TopComb.RotationGroup.sum_orbits_one_sub_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.sum_orbits_one_sub_inv

#check @TopComb.RotationGroup.HasPoleType
/--
info: 'TopComb.RotationGroup.HasPoleType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.HasPoleType

#check @TopComb.RotationGroup.poleType_cases
/--
info: 'TopComb.RotationGroup.poleType_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.poleType_cases

#check @TopComb.RotationGroup.HasPoleType.exists_smul_eq
/--
info: 'TopComb.RotationGroup.HasPoleType.exists_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.HasPoleType.exists_smul_eq

#check @TopComb.RotationGroup.exists_mulVec_eq_e₃
/--
info: 'TopComb.RotationGroup.exists_mulVec_eq_e₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.exists_mulVec_eq_e₃

#check @TopComb.RotationGroup.card_cyclicRotations
/--
info: 'TopComb.RotationGroup.card_cyclicRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.card_cyclicRotations

#check @TopComb.RotationGroup.eq_cyclicRotations
/--
info: 'TopComb.RotationGroup.eq_cyclicRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.eq_cyclicRotations

#check @TopComb.RotationGroup.card_setRotations_le
/--
info: 'TopComb.RotationGroup.card_setRotations_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.card_setRotations_le

#check @TopComb.RotationGroup.card_setRotations_le_offDiag
/--
info: 'TopComb.RotationGroup.card_setRotations_le_offDiag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.card_setRotations_le_offDiag

#check @TopComb.RotationGroup.card_setRotations_le_of_neg
/--
info: 'TopComb.RotationGroup.card_setRotations_le_of_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.card_setRotations_le_of_neg

#check @TopComb.RotationGroup.normalizer_axisRotations
/--
info: 'TopComb.RotationGroup.normalizer_axisRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.normalizer_axisRotations

#check @TopComb.RotationGroup.normalizer_axisSymmetries
/--
info: 'TopComb.RotationGroup.normalizer_axisSymmetries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.normalizer_axisSymmetries

#check @TopComb.RotationGroup.normalizer_dihedralRotations
/--
info: 'TopComb.RotationGroup.normalizer_dihedralRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.normalizer_dihedralRotations

#check @TopComb.RotationGroup.normalizer_cyclicRotations
/--
info: 'TopComb.RotationGroup.normalizer_cyclicRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.normalizer_cyclicRotations

#check @TopComb.RotationGroup.infinite_normalizer_quotient_cyclicRotations
/--
info: 'TopComb.RotationGroup.infinite_normalizer_quotient_cyclicRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.infinite_normalizer_quotient_cyclicRotations

#check @TopComb.RotationGroup.fixedDim
/--
info: 'TopComb.RotationGroup.fixedDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.fixedDim

#check @TopComb.RotationGroup.card_mul_fixedDim
/--
info: 'TopComb.RotationGroup.card_mul_fixedDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.card_mul_fixedDim

#check @TopComb.RotationGroup.irreducibleCharacter
/--
info: 'TopComb.RotationGroup.irreducibleCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.irreducibleCharacter

#check @TopComb.RotationGroup.HasIrreducibleCharacter
/--
info: 'TopComb.RotationGroup.HasIrreducibleCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.HasIrreducibleCharacter

#check @TopComb.RotationGroup.fixedDim_cyclicRotations
/--
info: 'TopComb.RotationGroup.fixedDim_cyclicRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.fixedDim_cyclicRotations

#check @TopComb.RotationGroup.HasPoleType.fixedDim_add
/--
info: 'TopComb.RotationGroup.HasPoleType.fixedDim_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.HasPoleType.fixedDim_add

#check @TopComb.RotationGroup.card_dihedralRotations
/--
info: 'TopComb.RotationGroup.card_dihedralRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.card_dihedralRotations

#check @TopComb.RotationGroup.fixedDim_dihedralRotations
/--
info: 'TopComb.RotationGroup.fixedDim_dihedralRotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationGroup.fixedDim_dihedralRotations

#check @TopComb.GlobalMackey.Balanced
/--
info: 'TopComb.GlobalMackey.Balanced' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.Balanced

#check @TopComb.GlobalMackey.Translation
/--
info: 'TopComb.GlobalMackey.Translation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.Translation

#check @TopComb.GlobalMackey.bisetComp
/--
info: 'TopComb.GlobalMackey.bisetComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.bisetComp

#check @TopComb.GlobalMackey.bisetComp_classOf
/--
info: 'TopComb.GlobalMackey.bisetComp_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.bisetComp_classOf

#check @TopComb.GlobalMackey.bisetComp_assoc
/--
info: 'TopComb.GlobalMackey.bisetComp_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.bisetComp_assoc

#check @TopComb.GlobalMackey.bisetComp_one_left
/--
info: 'TopComb.GlobalMackey.bisetComp_one_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.bisetComp_one_left

#check @TopComb.GlobalMackey.bisetComp_one_right
/--
info: 'TopComb.GlobalMackey.bisetComp_one_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.bisetComp_one_right

#check @TopComb.GlobalMackey.RightFree
/--
info: 'TopComb.GlobalMackey.RightFree' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.RightFree

#check @TopComb.GlobalMackey.graphSubgroup
/--
info: 'TopComb.GlobalMackey.graphSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.graphSubgroup

#check @TopComb.GlobalMackey.rightFree_quotient_iff
/--
info: 'TopComb.GlobalMackey.rightFree_quotient_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.rightFree_quotient_iff

#check @TopComb.GlobalMackey.rightFreePart
/--
info: 'TopComb.GlobalMackey.rightFreePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.rightFreePart

#check @TopComb.GlobalMackey.rightFreeBasis
/--
info: 'TopComb.GlobalMackey.rightFreeBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.rightFreeBasis

#check @TopComb.GlobalMackey.coe_rightFreeBasis_graph
/--
info: 'TopComb.GlobalMackey.coe_rightFreeBasis_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.coe_rightFreeBasis_graph

#check @TopComb.GlobalMackey.rightFreePart_eq_closure
/--
info: 'TopComb.GlobalMackey.rightFreePart_eq_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.rightFreePart_eq_closure

#check @TopComb.GlobalMackey.bisetComp_mem_rightFreePart
/--
info: 'TopComb.GlobalMackey.bisetComp_mem_rightFreePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.bisetComp_mem_rightFreePart

#check @TopComb.GlobalMackey.existsUnique_additive
/--
info: 'TopComb.GlobalMackey.existsUnique_additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.existsUnique_additive

#check @TopComb.GlobalMackey.GlobalGroup
/--
info: 'TopComb.GlobalMackey.GlobalGroup' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.GlobalGroup

#check @TopComb.GlobalMackey.graphFactorization
/--
info: 'TopComb.GlobalMackey.graphFactorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.graphFactorization

#check @TopComb.GlobalMackey.Tensor
/--
info: 'TopComb.GlobalMackey.Tensor' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.Tensor

#check @TopComb.GlobalMackey.tensorGraph
/--
info: 'TopComb.GlobalMackey.tensorGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.tensorGraph

#check @TopComb.GlobalMackey.tensorHom
/--
info: 'TopComb.GlobalMackey.tensorHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.tensorHom

#check @TopComb.GlobalMackey.tensorHom_classOf
/--
info: 'TopComb.GlobalMackey.tensorHom_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.tensorHom_classOf

#check @TopComb.GlobalMackey.tensorHom_graph
/--
info: 'TopComb.GlobalMackey.tensorHom_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.tensorHom_graph

#check @TopComb.GlobalMackey.tensorHom_one
/--
info: 'TopComb.GlobalMackey.tensorHom_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.tensorHom_one

#check @TopComb.GlobalMackey.tensorHom_comp
/--
info: 'TopComb.GlobalMackey.tensorHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.tensorHom_comp

#check @TopComb.GlobalMackey.bundleHom
/--
info: 'TopComb.GlobalMackey.bundleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.bundleHom

#check @TopComb.GlobalMackey.inductionHom
/--
info: 'TopComb.GlobalMackey.inductionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.inductionHom

#check @TopComb.GlobalMackey.restrictionHom
/--
info: 'TopComb.GlobalMackey.restrictionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.restrictionHom

#check @TopComb.GlobalMackey.bundleHom_eq_comp
/--
info: 'TopComb.GlobalMackey.bundleHom_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.bundleHom_eq_comp

#check @TopComb.GlobalMackey.globalBurnside
/--
info: 'TopComb.GlobalMackey.globalBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlobalMackey.globalBurnside

#check @TopComb.exists_biequivariant_retraction_subgroup
/--
info: 'TopComb.exists_biequivariant_retraction_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_biequivariant_retraction_subgroup

#check @TopComb.exists_transport_near_diagonal
/--
info: 'TopComb.exists_transport_near_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transport_near_diagonal

#check @TopComb.equivariantPullback
/--
info: 'TopComb.equivariantPullback' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantPullback

#check @TopComb.compactSpace_equivariantPullback
/--
info: 'TopComb.compactSpace_equivariantPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_equivariantPullback

#check @TopComb.IsGENR.pullback
/--
info: 'TopComb.IsGENR.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.pullback

#check @TopComb.exists_section_pow_index_eq_one
/--
info: 'TopComb.exists_section_pow_index_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_pow_index_eq_one

#check @TopComb.exists_finite_supplement
/--
info: 'TopComb.exists_finite_supplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_supplement

#check @TopComb.exists_perfect_subgroup_card_ge
/--
info: 'TopComb.exists_perfect_subgroup_card_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_perfect_subgroup_card_ge

#check @TopComb.finite_commutator_of_finiteIndex_central
/--
info: 'TopComb.finite_commutator_of_finiteIndex_central' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_commutator_of_finiteIndex_central

#check @TopComb.exists_pow_eq_pi_circle
/--
info: 'TopComb.exists_pow_eq_pi_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_eq_pi_circle

#check @TopComb.finite_perfect_of_isSolvable
/--
info: 'TopComb.finite_perfect_of_isSolvable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_perfect_of_isSolvable

#check @TopComb.exists_perfect_card_ge_of_not_isSolvable
/--
info: 'TopComb.exists_perfect_card_ge_of_not_isSolvable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_perfect_card_ge_of_not_isSolvable

#check @TopComb.finite_perfect_orbitTypes_iff
/--
info: 'TopComb.finite_perfect_orbitTypes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_perfect_orbitTypes_iff
