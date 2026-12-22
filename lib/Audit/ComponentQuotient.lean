module

import TopComb.GCW.OrbitSpaceCW
import TopComb.GCW.OrbitFree
import TopComb.GCW.OrbitFunctor

/-! Axiom audit for the component group, orbit spaces and cellular chains of II.3. -/

#check @TopComb.OrbitProjection.proj
/--
info: 'TopComb.OrbitProjection.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.proj

#check @TopComb.OrbitProjection.proj_eq
/--
info: 'TopComb.OrbitProjection.proj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.proj_eq

#check @TopComb.OrbitProjection.preimage_image
/--
info: 'TopComb.OrbitProjection.preimage_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.preimage_image

#check @TopComb.OrbitProjection.isClosed_image
/--
info: 'TopComb.OrbitProjection.isClosed_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.isClosed_image

#check @TopComb.OrbitProjection.smul_proj
/--
info: 'TopComb.OrbitProjection.smul_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.smul_proj

#check @TopComb.OrbitProjection.continuousSMul
/--
info: 'TopComb.OrbitProjection.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.continuousSMul

#check @TopComb.GCellAttachment.orbitAttachment
/--
info: 'TopComb.GCellAttachment.orbitAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.orbitAttachment

#check @TopComb.RelGCWComplex.orbitComplex
/--
info: 'TopComb.RelGCWComplex.orbitComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.orbitComplex

#check @TopComb.RelGCWComplex.orbitComplex_skeletonLT
/--
info: 'TopComb.RelGCWComplex.orbitComplex_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.orbitComplex_skeletonLT

#check @TopComb.RelGCWComplex.orbit_free
/--
info: 'TopComb.RelGCWComplex.orbit_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.orbit_free

#check @TopComb.DiskFamily.boundary
/--
info: 'TopComb.DiskFamily.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.boundary

#check @TopComb.DiskFamily.pair
/--
info: 'TopComb.DiskFamily.pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.pair

#check @TopComb.DiskFamily.onProduct
/--
info: 'TopComb.DiskFamily.onProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.onProduct

#check @TopComb.DiskFamily.onProduct_boundary
/--
info: 'TopComb.DiskFamily.onProduct_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.onProduct_boundary

#check @TopComb.DiskFamily.map
/--
info: 'TopComb.DiskFamily.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.map

#check @TopComb.DiskFamily.peel
/--
info: 'TopComb.DiskFamily.peel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.peel

#check @TopComb.DiskFamily.peel_mem
/--
info: 'TopComb.DiskFamily.peel_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.peel_mem

#check @TopComb.DiskFamily.peelIso
/--
info: 'TopComb.DiskFamily.peelIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.peelIso

#check @TopComb.DiskFamily.map_peel
/--
info: 'TopComb.DiskFamily.map_peel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.map_peel

#check @TopComb.DiskFamily.map_zero_eq
/--
info: 'TopComb.DiskFamily.map_zero_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.map_zero_eq

#check @TopComb.DiskFamily.onProduct_zero_isIso
/--
info: 'TopComb.DiskFamily.onProduct_zero_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.onProduct_zero_isIso

#check @TopComb.DiskFamily.empty_boundary_zero
/--
info: 'TopComb.DiskFamily.empty_boundary_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.empty_boundary_zero

#check @TopComb.DiskFamily.map_zero_isIso
/--
info: 'TopComb.DiskFamily.map_zero_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.map_zero_isIso

#check @TopComb.DiskFamily.map_isIso
/--
info: 'TopComb.DiskFamily.map_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.map_isIso

#check @TopComb.DiskFamily.shell
/--
info: 'TopComb.DiskFamily.shell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.shell

#check @TopComb.DiskFamily.boundary_subset_shell
/--
info: 'TopComb.DiskFamily.boundary_subset_shell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.boundary_subset_shell

#check @TopComb.DiskFamily.isOpen_shell
/--
info: 'TopComb.DiskFamily.isOpen_shell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.isOpen_shell

#check @TopComb.DiskFamily.isClosed_boundary
/--
info: 'TopComb.DiskFamily.isClosed_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.isClosed_boundary

#check @TopComb.GCellAttachment.Labels
/--
info: 'TopComb.GCellAttachment.Labels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.Labels

#check @TopComb.GCellAttachment.previous
/--
info: 'TopComb.GCellAttachment.previous' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.previous

#check @TopComb.GCellAttachment.chart
/--
info: 'TopComb.GCellAttachment.chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.chart

#check @TopComb.GCellAttachment.chart_mem_iff
/--
info: 'TopComb.GCellAttachment.chart_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.chart_mem_iff

#check @TopComb.GCellAttachment.chart_inj
/--
info: 'TopComb.GCellAttachment.chart_inj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.chart_inj

#check @TopComb.GCellAttachment.chart_surj
/--
info: 'TopComb.GCellAttachment.chart_surj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.chart_surj

#check @TopComb.GCellAttachment.isOpen_of_chart
/--
info: 'TopComb.GCellAttachment.isOpen_of_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.isOpen_of_chart

#check @TopComb.GCellAttachment.interiorChart
/--
info: 'TopComb.GCellAttachment.interiorChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.interiorChart

#check @TopComb.GCellAttachment.isOpenEmbedding_interiorChart
/--
info: 'TopComb.GCellAttachment.isOpenEmbedding_interiorChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.isOpenEmbedding_interiorChart

#check @TopComb.GCellAttachment.collar
/--
info: 'TopComb.GCellAttachment.collar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.collar

#check @TopComb.GCellAttachment.chart_collar
/--
info: 'TopComb.GCellAttachment.chart_collar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.chart_collar

#check @TopComb.GCellAttachment.isOpen_collar
/--
info: 'TopComb.GCellAttachment.isOpen_collar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.isOpen_collar

#check @TopComb.OrbitExcision.enlarge
/--
info: 'TopComb.OrbitExcision.enlarge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitExcision.enlarge

#check @TopComb.OrbitExcision.isIso_enlarge
/--
info: 'TopComb.OrbitExcision.isIso_enlarge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitExcision.isIso_enlarge

#check @TopComb.OrbitExcision.isIso_open
/--
info: 'TopComb.OrbitExcision.isIso_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitExcision.isIso_open

#check @TopComb.OrbitExcision.isIso_relative
/--
info: 'TopComb.OrbitExcision.isIso_relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitExcision.isIso_relative

#check @TopComb.DiskFamily.push
/--
info: 'TopComb.DiskFamily.push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.push

#check @TopComb.DiskFamily.push_zero
/--
info: 'TopComb.DiskFamily.push_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.push_zero

#check @TopComb.DiskFamily.push_fixed
/--
info: 'TopComb.DiskFamily.push_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.push_fixed

#check @TopComb.DiskFamily.push_shell
/--
info: 'TopComb.DiskFamily.push_shell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.push_shell

#check @TopComb.DiskFamily.push_one
/--
info: 'TopComb.DiskFamily.push_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.push_one

#check @TopComb.DiskFamily.pushAll
/--
info: 'TopComb.DiskFamily.pushAll' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.pushAll

#check @TopComb.DiskFamily.isIso_shell
/--
info: 'TopComb.DiskFamily.isIso_shell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.isIso_shell

#check @TopComb.GCellAttachment.exists_collar_deformation
/--
info: 'TopComb.GCellAttachment.exists_collar_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.exists_collar_deformation

#check @TopComb.GCellAttachment.chartMap
/--
info: 'TopComb.GCellAttachment.chartMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.chartMap

#check @TopComb.GCellAttachment.chartMap_isIso
/--
info: 'TopComb.GCellAttachment.chartMap_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.chartMap_isIso

#check @TopComb.GCellAttachment.orbitCoset
/--
info: 'TopComb.GCellAttachment.orbitCoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.orbitCoset

#check @TopComb.GCellAttachment.orbitLabels
/--
info: 'TopComb.GCellAttachment.orbitLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.orbitLabels

#check @TopComb.GCellAttachment.orbitLabels_surjective
/--
info: 'TopComb.GCellAttachment.orbitLabels_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.orbitLabels_surjective

#check @TopComb.GCellAttachment.orbitLabels_discrete
/--
info: 'TopComb.GCellAttachment.orbitLabels_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.orbitLabels_discrete

#check @TopComb.GCellAttachment.orbitLabels_chart
/--
info: 'TopComb.GCellAttachment.orbitLabels_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.orbitLabels_chart

#check @TopComb.GCellAttachment.orbitLabels_joined
/--
info: 'TopComb.GCellAttachment.orbitLabels_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.orbitLabels_joined

#check @TopComb.OrbitProjection.projectSet
/--
info: 'TopComb.OrbitProjection.projectSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.projectSet

#check @TopComb.OrbitProjection.onPair
/--
info: 'TopComb.OrbitProjection.onPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.onPair

#check @TopComb.GCellAttachment.characteristic
/--
info: 'TopComb.GCellAttachment.characteristic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.characteristic

#check @TopComb.GCellAttachment.characteristic_projection
/--
info: 'TopComb.GCellAttachment.characteristic_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.characteristic_projection

#check @TopComb.GCellAttachment.characteristic_isIso
/--
info: 'TopComb.GCellAttachment.characteristic_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.characteristic_isIso

#check @TopComb.GCellAttachment.orbit_isIso
/--
info: 'TopComb.GCellAttachment.orbit_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.orbit_isIso

#check @TopComb.RelGCWComplex.filteredPair
/--
info: 'TopComb.RelGCWComplex.filteredPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.filteredPair

#check @TopComb.RelGCWComplex.filteredTriple
/--
info: 'TopComb.RelGCWComplex.filteredTriple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.filteredTriple

#check @TopComb.RelGCWComplex.skeletalModule
/--
info: 'TopComb.RelGCWComplex.skeletalModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletalModule

#check @TopComb.RelGCWComplex.skeletalBoundary
/--
info: 'TopComb.RelGCWComplex.skeletalBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletalBoundary

#check @TopComb.RelGCWComplex.skeletalBoundary_eq
/--
info: 'TopComb.RelGCWComplex.skeletalBoundary_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletalBoundary_eq

#check @TopComb.RelGCWComplex.skeletalBoundary_sq
/--
info: 'TopComb.RelGCWComplex.skeletalBoundary_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletalBoundary_sq

#check @TopComb.RelGCWComplex.shift
/--
info: 'TopComb.RelGCWComplex.shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.shift

#check @TopComb.RelGCWComplex.shiftPair
/--
info: 'TopComb.RelGCWComplex.shiftPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.shiftPair

#check @TopComb.RelGCWComplex.shiftPair_fst
/--
info: 'TopComb.RelGCWComplex.shiftPair_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.shiftPair_fst

#check @TopComb.RelGCWComplex.shiftPair_one
/--
info: 'TopComb.RelGCWComplex.shiftPair_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.shiftPair_one

#check @TopComb.RelGCWComplex.shiftPair_mul
/--
info: 'TopComb.RelGCWComplex.shiftPair_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.shiftPair_mul

#check @TopComb.RelGCWComplex.shiftPair_snd
/--
info: 'TopComb.RelGCWComplex.shiftPair_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.shiftPair_snd

#check @TopComb.RelGCWComplex.skeletalAction
/--
info: 'TopComb.RelGCWComplex.skeletalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletalAction

#check @TopComb.RelGCWComplex.shiftPair_homotopy
/--
info: 'TopComb.RelGCWComplex.shiftPair_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.shiftPair_homotopy

#check @TopComb.RelGCWComplex.skeletalAction_eq
/--
info: 'TopComb.RelGCWComplex.skeletalAction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletalAction_eq

#check @TopComb.RelGCWComplex.shiftPair_boundary
/--
info: 'TopComb.RelGCWComplex.shiftPair_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.shiftPair_boundary

#check @TopComb.RelGCWComplex.le_ker_skeletalAction
/--
info: 'TopComb.RelGCWComplex.le_ker_skeletalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.le_ker_skeletalAction

#check @TopComb.RelGCWComplex.componentAction
/--
info: 'TopComb.RelGCWComplex.componentAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentAction

#check @TopComb.RelGCWComplex.componentAction_mk
/--
info: 'TopComb.RelGCWComplex.componentAction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentAction_mk

#check @TopComb.RelGCWComplex.componentDifferential
/--
info: 'TopComb.RelGCWComplex.componentDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentDifferential

#check @TopComb.RelGCWComplex.componentChains
/--
info: 'TopComb.RelGCWComplex.componentChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentChains

#check @TopComb.RelGCWComplex.componentChains_d_eq
/--
info: 'TopComb.RelGCWComplex.componentChains_d_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentChains_d_eq

#check @TopComb.RelGCWComplex.componentChains_d
/--
info: 'TopComb.RelGCWComplex.componentChains_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentChains_d

#check @TopComb.RelGCWComplex.componentCochains
/--
info: 'TopComb.RelGCWComplex.componentCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentCochains

#check @TopComb.RelGCWComplex.componentCohomology
/--
info: 'TopComb.RelGCWComplex.componentCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentCohomology

#check @TopComb.RelGCWComplex.stageIso
/--
info: 'TopComb.RelGCWComplex.stageIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.stageIso

#check @TopComb.RelGCWComplex.stagePairIso
/--
info: 'TopComb.RelGCWComplex.stagePairIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.stagePairIso

#check @TopComb.RelGCWComplex.stagePairIso_fst
/--
info: 'TopComb.RelGCWComplex.stagePairIso_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.stagePairIso_fst

#check @TopComb.RelGCWComplex.componentProjection
/--
info: 'TopComb.RelGCWComplex.componentProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentProjection

#check @TopComb.RelGCWComplex.componentProjection_fst
/--
info: 'TopComb.RelGCWComplex.componentProjection_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentProjection_fst

#check @TopComb.RelGCWComplex.componentProjection_snd
/--
info: 'TopComb.RelGCWComplex.componentProjection_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentProjection_snd

#check @TopComb.RelGCWComplex.componentProjection_shift
/--
info: 'TopComb.RelGCWComplex.componentProjection_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentProjection_shift

#check @TopComb.RelGCWComplex.componentMap
/--
info: 'TopComb.RelGCWComplex.componentMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentMap

#check @TopComb.RelGCWComplex.componentMap_shift
/--
info: 'TopComb.RelGCWComplex.componentMap_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentMap_shift

#check @TopComb.RelGCWComplex.componentMap_boundary
/--
info: 'TopComb.RelGCWComplex.componentMap_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentMap_boundary

#check @TopComb.RelGCWComplex.componentMap_isIso
/--
info: 'TopComb.RelGCWComplex.componentMap_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentMap_isIso

#check @TopComb.RelGCWComplex.componentIso
/--
info: 'TopComb.RelGCWComplex.componentIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentIso

#check @TopComb.RelGCWComplex.componentIso_hom
/--
info: 'TopComb.RelGCWComplex.componentIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentIso_hom

#check @TopComb.RelGCWComplex.componentIso_d
/--
info: 'TopComb.RelGCWComplex.componentIso_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentIso_d

#check @TopComb.RelGCWComplex.componentChainsIso
/--
info: 'TopComb.RelGCWComplex.componentChainsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentChainsIso

#check @TopComb.RelGCWComplex.componentChainsIso_hom
/--
info: 'TopComb.RelGCWComplex.componentChainsIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentChainsIso_hom

#check @TopComb.RelGCWComplex.componentCochainsIso
/--
info: 'TopComb.RelGCWComplex.componentCochainsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentCochainsIso

#check @TopComb.RelGCWComplex.componentCochainsIso_apply
/--
info: 'TopComb.RelGCWComplex.componentCochainsIso_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentCochainsIso_apply

#check @TopComb.RelGCWComplex.componentCohomologyIso
/--
info: 'TopComb.RelGCWComplex.componentCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentCohomologyIso

#check @TopComb.RelGCWComplex.componentCohomologyIso_inv
/--
info: 'TopComb.RelGCWComplex.componentCohomologyIso_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentCohomologyIso_inv

#check @TopComb.OrbitProjection.discrete_components
/--
info: 'TopComb.OrbitProjection.discrete_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.discrete_components

#check @TopComb.OrbitProjection.pathConnected_component
/--
info: 'TopComb.OrbitProjection.pathConnected_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.pathConnected_component

#check @TopComb.OrbitProjection.compact_component
/--
info: 'TopComb.OrbitProjection.compact_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.compact_component

#check @TopComb.OrbitProjection.t2_orbits
/--
info: 'TopComb.OrbitProjection.t2_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.t2_orbits

#check @TopComb.OrbitProjection.full
/--
info: 'TopComb.OrbitProjection.full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.full

#check @TopComb.OrbitProjection.full_preimage
/--
info: 'TopComb.OrbitProjection.full_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.full_preimage

#check @TopComb.OrbitProjection.full_closed
/--
info: 'TopComb.OrbitProjection.full_closed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.full_closed

#check @TopComb.OrbitProjection.full_smul
/--
info: 'TopComb.OrbitProjection.full_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitProjection.full_smul

#check @TopComb.GCellAttachment.fullAttachment
/--
info: 'TopComb.GCellAttachment.fullAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.fullAttachment

#check @TopComb.RelGCWComplex.fullOrbitComplex
/--
info: 'TopComb.RelGCWComplex.fullOrbitComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.fullOrbitComplex

#check @TopComb.RelGCWComplex.orbitCW
/--
info: 'TopComb.RelGCWComplex.orbitCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.orbitCW

#check @TopComb.DiskFamily.rootModule
/--
info: 'TopComb.DiskFamily.rootModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.rootModule

#check @TopComb.DiskFamily.pointClass
/--
info: 'TopComb.DiskFamily.pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.pointClass

#check @TopComb.DiskFamily.fromLabels
/--
info: 'TopComb.DiskFamily.fromLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.fromLabels

#check @TopComb.DiskFamily.fromLabels_single
/--
info: 'TopComb.DiskFamily.fromLabels_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.fromLabels_single

#check @TopComb.DiskFamily.toLabels
/--
info: 'TopComb.DiskFamily.toLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.toLabels

#check @TopComb.DiskFamily.pointClass_toLabels
/--
info: 'TopComb.DiskFamily.pointClass_toLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.pointClass_toLabels

#check @TopComb.DiskFamily.rootIso
/--
info: 'TopComb.DiskFamily.rootIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.rootIso

#check @TopComb.DiskFamily.group
/--
info: 'TopComb.DiskFamily.group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.group

#check @TopComb.DiskFamily.stepIso
/--
info: 'TopComb.DiskFamily.stepIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.stepIso

#check @TopComb.DiskFamily.generators
/--
info: 'TopComb.DiskFamily.generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.generators

#check @TopComb.DiskFamily.gen
/--
info: 'TopComb.DiskFamily.gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.gen

#check @TopComb.DiskFamily.gen_zero
/--
info: 'TopComb.DiskFamily.gen_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.gen_zero

#check @TopComb.DiskFamily.gen_succ
/--
info: 'TopComb.DiskFamily.gen_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.gen_succ

#check @TopComb.DiskFamily.stepIso_natural
/--
info: 'TopComb.DiskFamily.stepIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.stepIso_natural

#check @TopComb.DiskFamily.map_gen
/--
info: 'TopComb.DiskFamily.map_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.map_gen

#check @TopComb.DiskFamily.atLabel
/--
info: 'TopComb.DiskFamily.atLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.atLabel

#check @TopComb.DiskFamily.atLabel_map
/--
info: 'TopComb.DiskFamily.atLabel_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.atLabel_map

#check @TopComb.DiskFamily.labelledIso
/--
info: 'TopComb.DiskFamily.labelledIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.labelledIso

#check @TopComb.DiskFamily.labelledIso_apply
/--
info: 'TopComb.DiskFamily.labelledIso_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskFamily.labelledIso_apply

#check @TopComb.GCellAttachment.labelledIso
/--
info: 'TopComb.GCellAttachment.labelledIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.labelledIso

#check @TopComb.GCellAttachment.labelBasis
/--
info: 'TopComb.GCellAttachment.labelBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.labelBasis

#check @TopComb.GCellAttachment.labelBasis_apply
/--
info: 'TopComb.GCellAttachment.labelBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.labelBasis_apply

#check @TopComb.RelGCWComplex.componentIndex
/--
info: 'TopComb.RelGCWComplex.componentIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentIndex

#check @TopComb.RelGCWComplex.componentBasis
/--
info: 'TopComb.RelGCWComplex.componentBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentBasis

#check @TopComb.RelGCWComplex.componentDisk
/--
info: 'TopComb.RelGCWComplex.componentDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentDisk

#check @TopComb.RelGCWComplex.componentDisk_fst
/--
info: 'TopComb.RelGCWComplex.componentDisk_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentDisk_fst

#check @TopComb.RelGCWComplex.componentBasis_apply
/--
info: 'TopComb.RelGCWComplex.componentBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentBasis_apply

#check @TopComb.RelGCWComplex.componentDisk_shift
/--
info: 'TopComb.RelGCWComplex.componentDisk_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentDisk_shift

#check @TopComb.RelGCWComplex.componentBasis_smul
/--
info: 'TopComb.RelGCWComplex.componentBasis_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentBasis_smul

#check @TopComb.RelGCWComplex.freeComponentIndex
/--
info: 'TopComb.RelGCWComplex.freeComponentIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.freeComponentIndex

#check @TopComb.RelGCWComplex.componentChainsIsoFree
/--
info: 'TopComb.RelGCWComplex.componentChainsIsoFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentChainsIsoFree

#check @TopComb.RelGCWComplex.componentCochainsEquiv
/--
info: 'TopComb.RelGCWComplex.componentCochainsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.componentCochainsEquiv

#check @TopComb.RelGCWComplex.isZero_componentCohomology_of_isEmpty
/--
info: 'TopComb.RelGCWComplex.isZero_componentCohomology_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isZero_componentCohomology_of_isEmpty

#check @TopComb.RelGCWComplex.CellularGMap.stage
/--
info: 'TopComb.RelGCWComplex.CellularGMap.stage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.stage

#check @TopComb.RelGCWComplex.CellularGMap.onFiltration
/--
info: 'TopComb.RelGCWComplex.CellularGMap.onFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.onFiltration

#check @TopComb.RelGCWComplex.CellularGMap.shift_onFiltration
/--
info: 'TopComb.RelGCWComplex.CellularGMap.shift_onFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.shift_onFiltration

#check @TopComb.RelGCWComplex.CellularGMap.onFiltration_boundary
/--
info: 'TopComb.RelGCWComplex.CellularGMap.onFiltration_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.onFiltration_boundary

#check @TopComb.RelGCWComplex.CellularGMap.componentMapApp
/--
info: 'TopComb.RelGCWComplex.CellularGMap.componentMapApp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.componentMapApp

#check @TopComb.RelGCWComplex.CellularGMap.componentChainsMap
/--
info: 'TopComb.RelGCWComplex.CellularGMap.componentChainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.componentChainsMap

#check @TopComb.RelGCWComplex.CellularGMap.componentCochainsMap
/--
info: 'TopComb.RelGCWComplex.CellularGMap.componentCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.componentCochainsMap

#check @TopComb.RelGCWComplex.CellularGMap.componentCochainsMap_apply
/--
info: 'TopComb.RelGCWComplex.CellularGMap.componentCochainsMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.componentCochainsMap_apply

#check @TopComb.RelGCWComplex.CellularGMap.componentCohomologyMap
/--
info: 'TopComb.RelGCWComplex.CellularGMap.componentCohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.CellularGMap.componentCohomologyMap
