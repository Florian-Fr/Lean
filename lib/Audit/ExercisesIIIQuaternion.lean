module

import TopComb.Cech.QuaternionThomMaps
import TopComb.Cech.QuaternionThomFibre
import TopComb.Cech.QuaternionThomBundle
import TopComb.Cech.QuaternionThomFree
import TopComb.Cech.QuaternionThomSemifree
import TopComb.Cech.QuaternionGysinSequence
import TopComb.Cech.QuaternionGysinUnit
import TopComb.Cech.SemifreeElementary
import TopComb.Cech.SmithQuotientSphereAlgebra
import TopComb.Cech.SmithQuotientSphereComplex
import TopComb.Cech.SmithQuotientSphereCech
import TopComb.Cech.SmithQuotientSphereIntegral

/-! # Axiom audit of the library: Exercises III.3, III.10 and III.12

Prints the main results behind Exercises III.3, III.10 and III.12 of Bredon's *Introduction to
Compact Transformation Groups* and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ExercisesIIIQuaternion.lean`. -/

#check TopComb.Cech.EvenThom.thomMap
/--
info: 'TopComb.Cech.EvenThom.thomMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.thomMap

#check TopComb.Cech.EvenThom.thomMapIn
/--
info: 'TopComb.Cech.EvenThom.thomMapIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.thomMapIn

#check TopComb.Cech.EvenThom.thomMap_cohomologyMapOfSubset
/--
info: 'TopComb.Cech.EvenThom.thomMap_cohomologyMapOfSubset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.thomMap_cohomologyMapOfSubset

#check TopComb.Cech.EvenThom.cohomologyToIn_thomMap
/--
info: 'TopComb.Cech.EvenThom.cohomologyToIn_thomMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.cohomologyToIn_thomMap

#check TopComb.Cech.EvenThom.cohomologyInConnecting_thomMapIn
/--
info: 'TopComb.Cech.EvenThom.cohomologyInConnecting_thomMapIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.cohomologyInConnecting_thomMapIn

#check TopComb.Cech.EvenThom.IsThom
/--
info: 'TopComb.Cech.EvenThom.IsThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThom

#check TopComb.Cech.EvenThom.IsThomIn
/--
info: 'TopComb.Cech.EvenThom.IsThomIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThomIn

#check TopComb.Cech.EvenThom.IsThom.of_isThomIn_left
/--
info: 'TopComb.Cech.EvenThom.IsThom.of_isThomIn_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThom.of_isThomIn_left

#check TopComb.Cech.EvenThom.IsThom.of_isThomIn_right
/--
info: 'TopComb.Cech.EvenThom.IsThom.of_isThomIn_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThom.of_isThomIn_right

#check TopComb.Cech.EvenThom.IsThomIn.of_isThom
/--
info: 'TopComb.Cech.EvenThom.IsThomIn.of_isThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThomIn.of_isThom

#check TopComb.Cech.EvenThom.isThom_iff_two
/--
info: 'TopComb.Cech.EvenThom.isThom_iff_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.isThom_iff_two

#check TopComb.Cech.eq_zero_of_points
/--
info: 'TopComb.Cech.eq_zero_of_points' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_points

#check TopComb.Cech.EvenThom.isThom_iff
/--
info: 'TopComb.Cech.EvenThom.isThom_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.isThom_iff

#check TopComb.Cech.EvenThom.IsThom.of_homeomorph
/--
info: 'TopComb.Cech.EvenThom.IsThom.of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThom.of_homeomorph

#check TopComb.Cech.EvenThom.prodClass
/--
info: 'TopComb.Cech.EvenThom.prodClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.prodClass

#check TopComb.Cech.EvenThom.cohomologyMap_prodClass
/--
info: 'TopComb.Cech.EvenThom.cohomologyMap_prodClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.cohomologyMap_prodClass

#check TopComb.Cech.EvenThom.IsThomFibre
/--
info: 'TopComb.Cech.EvenThom.IsThomFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThomFibre

#check TopComb.Cech.EvenThom.IsThomFibre.of_homeomorph
/--
info: 'TopComb.Cech.EvenThom.IsThomFibre.of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThomFibre.of_homeomorph

#check TopComb.Cech.EvenThom.exists_isThomFibre_disk
/--
info: 'TopComb.Cech.EvenThom.exists_isThomFibre_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_isThomFibre_disk

#check TopComb.Cech.EvenThom.crossClass
/--
info: 'TopComb.Cech.EvenThom.crossClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.crossClass

#check TopComb.Cech.EvenThom.cup_crossClass
/--
info: 'TopComb.Cech.EvenThom.cup_crossClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.cup_crossClass

#check TopComb.Cech.EvenThom.IsThomFibre.prod
/--
info: 'TopComb.Cech.EvenThom.IsThomFibre.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThomFibre.prod

#check TopComb.Cech.EvenThom.IsThomFibre.eq_prodClass
/--
info: 'TopComb.Cech.EvenThom.IsThomFibre.eq_prodClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThomFibre.eq_prodClass

#check TopComb.Cech.EvenThom.exists_isThomFibre_closedBall
/--
info: 'TopComb.Cech.EvenThom.exists_isThomFibre_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_isThomFibre_closedBall

#check TopComb.Cech.EvenThom.IsFibreBundle
/--
info: 'TopComb.Cech.EvenThom.IsFibreBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsFibreBundle

#check TopComb.Cech.EvenThom.HasTrivialization
/--
info: 'TopComb.Cech.EvenThom.HasTrivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.HasTrivialization

#check TopComb.Cech.EvenThom.IsFibreInvariant
/--
info: 'TopComb.Cech.EvenThom.IsFibreInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsFibreInvariant

#check TopComb.Cech.EvenThom.IsBundleClass
/--
info: 'TopComb.Cech.EvenThom.IsBundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClass

#check TopComb.Cech.EvenThom.IsBundleClass.cohomologyMap_bundleChart
/--
info: 'TopComb.Cech.EvenThom.IsBundleClass.cohomologyMap_bundleChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClass.cohomologyMap_bundleChart

#check TopComb.Cech.EvenThom.IsBundleClass.isThom_of_union
/--
info: 'TopComb.Cech.EvenThom.IsBundleClass.isThom_of_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClass.isThom_of_union

#check TopComb.Cech.EvenThom.IsBundleClass.isThom
/--
info: 'TopComb.Cech.EvenThom.IsBundleClass.isThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClass.isThom

#check TopComb.Cech.EvenThom.IsBundleClass.unique
/--
info: 'TopComb.Cech.EvenThom.IsBundleClass.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClass.unique

#check TopComb.Cech.EvenThom.IsBundleClassOver
/--
info: 'TopComb.Cech.EvenThom.IsBundleClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClassOver

#check TopComb.Cech.EvenThom.IsBundleClassOver.chartMapOver
/--
info: 'TopComb.Cech.EvenThom.IsBundleClassOver.chartMapOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClassOver.chartMapOver

#check TopComb.Cech.EvenThom.bijective_chartMapOver
/--
info: 'TopComb.Cech.EvenThom.bijective_chartMapOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.bijective_chartMapOver

#check TopComb.Cech.EvenThom.IsBundleClassOver.eq_of_trivialization
/--
info: 'TopComb.Cech.EvenThom.IsBundleClassOver.eq_of_trivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClassOver.eq_of_trivialization

#check TopComb.Cech.EvenThom.exists_isBundleClassOver
/--
info: 'TopComb.Cech.EvenThom.exists_isBundleClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_isBundleClassOver

#check TopComb.Cech.EvenThom.IsBundleClassOver.exists_union
/--
info: 'TopComb.Cech.EvenThom.IsBundleClassOver.exists_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsBundleClassOver.exists_union

#check TopComb.Cech.EvenThom.exists_isBundleClass
/--
info: 'TopComb.Cech.EvenThom.exists_isBundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_isBundleClass

#check TopComb.Cech.EvenThom.coneMap
/--
info: 'TopComb.Cech.EvenThom.coneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.coneMap

#check TopComb.Cech.EvenThom.isFibreBundle_coneMap
/--
info: 'TopComb.Cech.EvenThom.isFibreBundle_coneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.isFibreBundle_coneMap

#check TopComb.Cech.EvenThom.HasOrbitSection
/--
info: 'TopComb.Cech.EvenThom.HasOrbitSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.HasOrbitSection

#check TopComb.Cech.EvenThom.hasOrbitSection_sUnion
/--
info: 'TopComb.Cech.EvenThom.hasOrbitSection_sUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.hasOrbitSection_sUnion

#check TopComb.Cech.EvenThom.exists_local_orbitSection
/--
info: 'TopComb.Cech.EvenThom.exists_local_orbitSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_local_orbitSection

#check TopComb.Cech.EvenThom.HasOrbitSection.hasTrivialization
/--
info: 'TopComb.Cech.EvenThom.HasOrbitSection.hasTrivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.HasOrbitSection.hasTrivialization

#check TopComb.Cech.EvenThom.coneHomeomorph
/--
info: 'TopComb.Cech.EvenThom.coneHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.coneHomeomorph

#check TopComb.Cech.EvenThom.exists_isThomFibre_cone
/--
info: 'TopComb.Cech.EvenThom.exists_isThomFibre_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_isThomFibre_cone

#check TopComb.Cech.EvenThom.IsThomGroup
/--
info: 'TopComb.Cech.EvenThom.IsThomGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.IsThomGroup

#check TopComb.Cech.EvenThom.cohomologyMap_coneMap
/--
info: 'TopComb.Cech.EvenThom.cohomologyMap_coneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.cohomologyMap_coneMap

#check TopComb.Cech.EvenThom.orbitQuotientMap
/--
info: 'TopComb.Cech.EvenThom.orbitQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.orbitQuotientMap

#check TopComb.Cech.EvenThom.orbitCylMap
/--
info: 'TopComb.Cech.EvenThom.orbitCylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.orbitCylMap

#check TopComb.Cech.EvenThom.exists_closed_cover_trivializations
/--
info: 'TopComb.Cech.EvenThom.exists_closed_cover_trivializations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exists_closed_cover_trivializations

#check TopComb.Cech.EvenThom.freeThomClass
/--
info: 'TopComb.Cech.EvenThom.freeThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.freeThomClass

#check TopComb.Cech.EvenThom.isThom_freeThomClass
/--
info: 'TopComb.Cech.EvenThom.isThom_freeThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.isThom_freeThomClass

#check TopComb.Cech.EvenThom.cohomologyMap_freeThomClass
/--
info: 'TopComb.Cech.EvenThom.cohomologyMap_freeThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.cohomologyMap_freeThomClass

#check TopComb.Cech.EvenThom.outsidePart
/--
info: 'TopComb.Cech.EvenThom.outsidePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.outsidePart

#check TopComb.Cech.EvenThom.preimage_outsideCyl
/--
info: 'TopComb.Cech.EvenThom.preimage_outsideCyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.preimage_outsideCyl

#check TopComb.Cech.EvenThom.bijective_outsideBase
/--
info: 'TopComb.Cech.EvenThom.bijective_outsideBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.bijective_outsideBase

#check TopComb.Cech.EvenThom.bijective_outsideCyl
/--
info: 'TopComb.Cech.EvenThom.bijective_outsideCyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.bijective_outsideCyl

#check TopComb.Cech.EvenThom.cohomologyMap_cylMap_thomMap
/--
info: 'TopComb.Cech.EvenThom.cohomologyMap_cylMap_thomMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.cohomologyMap_cylMap_thomMap

#check TopComb.Cech.EvenThom.outsidePart_free
/--
info: 'TopComb.Cech.EvenThom.outsidePart_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.outsidePart_free

#check TopComb.Cech.EvenThom.finitistic_outsidePart
/--
info: 'TopComb.Cech.EvenThom.finitistic_outsidePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.finitistic_outsidePart

#check TopComb.Cech.EvenThom.semifreeEquiv
/--
info: 'TopComb.Cech.EvenThom.semifreeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.semifreeEquiv

#check TopComb.Cech.EvenThom.restrictMap_semifreeEquiv
/--
info: 'TopComb.Cech.EvenThom.restrictMap_semifreeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.restrictMap_semifreeEquiv

#check TopComb.Cech.EvenThom.semifreeDiagramIso
/--
info: 'TopComb.Cech.EvenThom.semifreeDiagramIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.semifreeDiagramIso

#check TopComb.Cech.EvenThom.semifreeThomIso
/--
info: 'TopComb.Cech.EvenThom.semifreeThomIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.semifreeThomIso

#check TopComb.Cech.EvenThom.semifreeThomIso_inv_restrictMap
/--
info: 'TopComb.Cech.EvenThom.semifreeThomIso_inv_restrictMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.semifreeThomIso_inv_restrictMap

#check TopComb.Cech.EvenThom.subsingleton_cohomology_semifree
/--
info: 'TopComb.Cech.EvenThom.subsingleton_cohomology_semifree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.subsingleton_cohomology_semifree

#check TopComb.Cech.EvenThom.smithGysinBaseEquiv
/--
info: 'TopComb.Cech.EvenThom.smithGysinBaseEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinBaseEquiv

#check TopComb.Cech.EvenThom.smithGysinAugEquiv
/--
info: 'TopComb.Cech.EvenThom.smithGysinAugEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinAugEquiv

#check TopComb.Cech.EvenThom.smithGysinFixedEquiv
/--
info: 'TopComb.Cech.EvenThom.smithGysinFixedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinFixedEquiv

#check TopComb.Cech.EvenThom.smithGysinPullback
/--
info: 'TopComb.Cech.EvenThom.smithGysinPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinPullback

#check TopComb.Cech.EvenThom.smithGysinRestrict
/--
info: 'TopComb.Cech.EvenThom.smithGysinRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinRestrict

#check TopComb.Cech.EvenThom.smithGysinBoundary
/--
info: 'TopComb.Cech.EvenThom.smithGysinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinBoundary

#check TopComb.Cech.EvenThom.smithGysinEuler
/--
info: 'TopComb.Cech.EvenThom.smithGysinEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinEuler

#check TopComb.Cech.EvenThom.smithGysinFixedConnecting
/--
info: 'TopComb.Cech.EvenThom.smithGysinFixedConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinFixedConnecting

#check TopComb.Cech.EvenThom.smithGysinMap₂
/--
info: 'TopComb.Cech.EvenThom.smithGysinMap₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinMap₂

#check TopComb.Cech.EvenThom.smithGysinMap₃
/--
info: 'TopComb.Cech.EvenThom.smithGysinMap₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinMap₃

#check TopComb.Cech.EvenThom.smithGysinPullback_baseEquiv_symm
/--
info: 'TopComb.Cech.EvenThom.smithGysinPullback_baseEquiv_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinPullback_baseEquiv_symm

#check TopComb.Cech.EvenThom.smithGysinRestrict_augEquiv
/--
info: 'TopComb.Cech.EvenThom.smithGysinRestrict_augEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.smithGysinRestrict_augEquiv

#check TopComb.Cech.EvenThom.exact_smithGysin₁
/--
info: 'TopComb.Cech.EvenThom.exact_smithGysin₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exact_smithGysin₁

#check TopComb.Cech.EvenThom.exact_smithGysin₂
/--
info: 'TopComb.Cech.EvenThom.exact_smithGysin₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exact_smithGysin₂

#check TopComb.Cech.EvenThom.exact_smithGysin₃
/--
info: 'TopComb.Cech.EvenThom.exact_smithGysin₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exact_smithGysin₃

#check TopComb.Cech.EvenThom.injective_smithGysinPullback_zero
/--
info: 'TopComb.Cech.EvenThom.injective_smithGysinPullback_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.injective_smithGysinPullback_zero

#check TopComb.Cech.EvenThom.exact_smithGysinPullback_restrict
/--
info: 'TopComb.Cech.EvenThom.exact_smithGysinPullback_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exact_smithGysinPullback_restrict

#check TopComb.Cech.EvenThom.exact_smithGysinRestrict_fixedConnecting
/--
info: 'TopComb.Cech.EvenThom.exact_smithGysinRestrict_fixedConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exact_smithGysinRestrict_fixedConnecting

#check TopComb.Cech.EvenThom.exact_smithGysinFixedConnecting_pullback
/--
info: 'TopComb.Cech.EvenThom.exact_smithGysinFixedConnecting_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.exact_smithGysinFixedConnecting_pullback

#check TopComb.Cech.EvenThom.isFiniteDimRealLieGroup_of_injective_toUnits
/--
info: 'TopComb.Cech.EvenThom.isFiniteDimRealLieGroup_of_injective_toUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.isFiniteDimRealLieGroup_of_injective_toUnits

#check TopComb.Cech.EvenThom.isFiniteDimRealLieGroup_unitQuaternion
/--
info: 'TopComb.Cech.EvenThom.isFiniteDimRealLieGroup_unitQuaternion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.isFiniteDimRealLieGroup_unitQuaternion

#check TopComb.Cech.EvenThom.quaternionFibreClass
/--
info: 'TopComb.Cech.EvenThom.quaternionFibreClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.quaternionFibreClass

#check TopComb.Cech.EvenThom.quaternionThomIso
/--
info: 'TopComb.Cech.EvenThom.quaternionThomIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.quaternionThomIso

#check TopComb.Cech.EvenThom.subsingleton_cohomology_unitQuaternion
/--
info: 'TopComb.Cech.EvenThom.subsingleton_cohomology_unitQuaternion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.EvenThom.subsingleton_cohomology_unitQuaternion

#check TopComb.Cech.not_semifree_of_card_eq_prime_sq
/--
info: 'TopComb.Cech.not_semifree_of_card_eq_prime_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_semifree_of_card_eq_prime_sq

#check TopComb.Cech.exists_isMixedGroup_of_transfer
/--
info: 'TopComb.Cech.exists_isMixedGroup_of_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isMixedGroup_of_transfer

#check TopComb.Cech.IsMixedGroup.card_range
/--
info: 'TopComb.Cech.IsMixedGroup.card_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsMixedGroup.card_range

#check TopComb.Cech.IsMixedGroup.card_eq
/--
info: 'TopComb.Cech.IsMixedGroup.card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsMixedGroup.card_eq

#check TopComb.Cech.isMixedGroup_of_homology_sequence
/--
info: 'TopComb.Cech.isMixedGroup_of_homology_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isMixedGroup_of_homology_sequence

#check TopComb.Cech.isMixedGroup_of_cohomology_sequence
/--
info: 'TopComb.Cech.isMixedGroup_of_cohomology_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isMixedGroup_of_cohomology_sequence

#check TopComb.Cech.quotientSphere_homology_groups_of_even
/--
info: 'TopComb.Cech.quotientSphere_homology_groups_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientSphere_homology_groups_of_even

#check TopComb.Cech.quotientSphere_homology_groups_of_odd
/--
info: 'TopComb.Cech.quotientSphere_homology_groups_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientSphere_homology_groups_of_odd

#check TopComb.Cech.quotientSphere_cohomology_groups_of_even
/--
info: 'TopComb.Cech.quotientSphere_cohomology_groups_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientSphere_cohomology_groups_of_even

#check TopComb.Cech.quotientSphere_cohomology_groups_of_odd
/--
info: 'TopComb.Cech.quotientSphere_cohomology_groups_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientSphere_cohomology_groups_of_odd

#check TopComb.Cech.le_of_transfer_comp_eq
/--
info: 'TopComb.Cech.le_of_transfer_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.le_of_transfer_comp_eq

#check TopComb.Cech.eq_self_of_comp_transfer_eq
/--
info: 'TopComb.Cech.eq_self_of_comp_transfer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_self_of_comp_transfer_eq

#check TopComb.Smith.IsFixedSphere
/--
info: 'TopComb.Smith.IsFixedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsFixedSphere

#check TopComb.Smith.rankENat_quotient_homology_of_sphere_top
/--
info: 'TopComb.Smith.rankENat_quotient_homology_of_sphere_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_quotient_homology_of_sphere_top

#check TopComb.Smith.rankENat_quotient_homology_of_isFixedSphere
/--
info: 'TopComb.Smith.rankENat_quotient_homology_of_isFixedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_quotient_homology_of_isFixedSphere

#check TopComb.Smith.homologyReduction
/--
info: 'TopComb.Smith.homologyReduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyReduction

#check TopComb.Smith.homologyBockstein
/--
info: 'TopComb.Smith.homologyBockstein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyBockstein

#check TopComb.Smith.exists_nsmul_ne_zero
/--
info: 'TopComb.Smith.exists_nsmul_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_nsmul_ne_zero

#check TopComb.Smith.intTransfer
/--
info: 'TopComb.Smith.intTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.intTransfer

#check TopComb.Smith.intProjection
/--
info: 'TopComb.Smith.intProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.intProjection

#check TopComb.Smith.exists_isFixedSphere
/--
info: 'TopComb.Smith.exists_isFixedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_isFixedSphere

#check TopComb.Smith.isMixedGroup_quotient_homology
/--
info: 'TopComb.Smith.isMixedGroup_quotient_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isMixedGroup_quotient_homology

#check TopComb.Smith.odd_iff_forall_homologyMap_eq_id
/--
info: 'TopComb.Smith.odd_iff_forall_homologyMap_eq_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.odd_iff_forall_homologyMap_eq_id

#check TopComb.Cech.IsFixedCohomologySphere
/--
info: 'TopComb.Cech.IsFixedCohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFixedCohomologySphere

#check TopComb.Cech.rankENat_smithCohomology_sphere_le
/--
info: 'TopComb.Cech.rankENat_smithCohomology_sphere_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_smithCohomology_sphere_le

#check TopComb.Cech.one_le_rankENat_smithCohomology_zero_one
/--
info: 'TopComb.Cech.one_le_rankENat_smithCohomology_zero_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_le_rankENat_smithCohomology_zero_one

#check TopComb.Cech.one_le_rankENat_smithCohomology_sphere
/--
info: 'TopComb.Cech.one_le_rankENat_smithCohomology_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_le_rankENat_smithCohomology_sphere

#check TopComb.Cech.rankENat_smithCohomology_sphere
/--
info: 'TopComb.Cech.rankENat_smithCohomology_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_smithCohomology_sphere

#check TopComb.Cech.finrank_range_orbitTripleRestriction_le
/--
info: 'TopComb.Cech.finrank_range_orbitTripleRestriction_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_range_orbitTripleRestriction_le

#check TopComb.Cech.rankENat_quotient_cohomology_of_isFixedCohomologySphere
/--
info: 'TopComb.Cech.rankENat_quotient_cohomology_of_isFixedCohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_quotient_cohomology_of_isFixedCohomologySphere

#check TopComb.Cech.cohomologyReduction
/--
info: 'TopComb.Cech.cohomologyReduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyReduction

#check TopComb.Cech.cohomologyBockstein
/--
info: 'TopComb.Cech.cohomologyBockstein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyBockstein

#check TopComb.Cech.intPullback
/--
info: 'TopComb.Cech.intPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intPullback

#check TopComb.Cech.intCohomologyTransfer
/--
info: 'TopComb.Cech.intCohomologyTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intCohomologyTransfer

#check TopComb.Cech.exists_isFixedCohomologySphere
/--
info: 'TopComb.Cech.exists_isFixedCohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isFixedCohomologySphere

#check TopComb.Cech.isMixedGroup_quotient_cohomology
/--
info: 'TopComb.Cech.isMixedGroup_quotient_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isMixedGroup_quotient_cohomology

#check TopComb.Cech.odd_iff_forall_smulCohomologyMap_eq_id
/--
info: 'TopComb.Cech.odd_iff_forall_smulCohomologyMap_eq_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.odd_iff_forall_smulCohomologyMap_eq_id
