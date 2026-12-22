module

import TopComb.TransformationGroups.TwistedBundles
import TopComb.TransformationGroups.TwistedRealBundles
import TopComb.TransformationGroups.TwistedBundleLocal
import TopComb.TransformationGroups.TwistedBundleNumerable

/-! Axiom audit for twisted principal bundles in tom Dieck I(8.7)–(8.10), the graph
models of local objects, the Lie group criterion and countable numerability. -/

#check @TopComb.TwistedBundle.prodHomeomorph
/--
info: 'TopComb.TwistedBundle.prodHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.prodHomeomorph

#check @TopComb.TwistedBundle.continuous_left
/--
info: 'TopComb.TwistedBundle.continuous_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_left

#check @TopComb.TwistedBundle.continuous_right
/--
info: 'TopComb.TwistedBundle.continuous_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_right

#check @TopComb.TwistedBundle.continuous_mk
/--
info: 'TopComb.TwistedBundle.continuous_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_mk

#check @TopComb.TwistedBundle.isTopologicalGroup
/--
info: 'TopComb.TwistedBundle.isTopologicalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isTopologicalGroup

#check @TopComb.TwistedBundle.compactSpace
/--
info: 'TopComb.TwistedBundle.compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.compactSpace

#check @TopComb.TwistedBundle.leftAction
/--
info: 'TopComb.TwistedBundle.leftAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.leftAction

#check @TopComb.TwistedBundle.rightAction
/--
info: 'TopComb.TwistedBundle.rightAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.rightAction

#check @TopComb.TwistedBundle.smul_twist
/--
info: 'TopComb.TwistedBundle.smul_twist' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.smul_twist

#check @TopComb.IsTwistedBundle
/--
info: 'TopComb.IsTwistedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle

#check @TopComb.IsTwistedBundle.action
/--
info: 'TopComb.IsTwistedBundle.action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.action

#check @TopComb.IsTwistedBundle.continuousSMul_action
/--
info: 'TopComb.IsTwistedBundle.continuousSMul_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.continuousSMul_action

#check @TopComb.IsTwistedBundle.proj_action
/--
info: 'TopComb.IsTwistedBundle.proj_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.proj_action

#check @TopComb.TwistedCocycle
/--
info: 'TopComb.TwistedCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle

#check @TopComb.TwistedCocycle.map_one
/--
info: 'TopComb.TwistedCocycle.map_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.map_one

#check @TopComb.TwistedCocycle.graphHom
/--
info: 'TopComb.TwistedCocycle.graphHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.graphHom

#check @TopComb.TwistedCocycle.graph
/--
info: 'TopComb.TwistedCocycle.graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.graph

#check @TopComb.TwistedCocycle.mem_graph_iff
/--
info: 'TopComb.TwistedCocycle.mem_graph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.mem_graph_iff

#check @TopComb.TwistedCocycle.isClosed_graph
/--
info: 'TopComb.TwistedCocycle.isClosed_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.isClosed_graph

#check @TopComb.TwistedCocycle.proj
/--
info: 'TopComb.TwistedCocycle.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.proj

#check @TopComb.TwistedCocycle.proj_mk
/--
info: 'TopComb.TwistedCocycle.proj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.proj_mk

#check @TopComb.TwistedCocycle.continuous_proj
/--
info: 'TopComb.TwistedCocycle.continuous_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.continuous_proj

#check @TopComb.TwistedCocycle.proj_smul
/--
info: 'TopComb.TwistedCocycle.proj_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.proj_smul

#check @TopComb.TwistedCocycle.mk_injective
/--
info: 'TopComb.TwistedCocycle.mk_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.mk_injective

#check @TopComb.TwistedCocycle.mk_mul
/--
info: 'TopComb.TwistedCocycle.mk_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.mk_mul

#check @TopComb.TwistedCocycle.chartMap
/--
info: 'TopComb.TwistedCocycle.chartMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.chartMap

#check @TopComb.TwistedCocycle.proj_chartMap
/--
info: 'TopComb.TwistedCocycle.proj_chartMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.proj_chartMap

#check @TopComb.TwistedCocycle.chartMap_bijective
/--
info: 'TopComb.TwistedCocycle.chartMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.chartMap_bijective

#check @TopComb.TwistedCocycle.continuous_chartMap_symm
/--
info: 'TopComb.TwistedCocycle.continuous_chartMap_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.continuous_chartMap_symm

#check @TopComb.TwistedCocycle.chart
/--
info: 'TopComb.TwistedCocycle.chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.chart

#check @TopComb.TwistedCocycle.chart_equivariant
/--
info: 'TopComb.TwistedCocycle.chart_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.chart_equivariant

#check @TopComb.TwistedCocycle.isTwistedBundle
/--
info: 'TopComb.TwistedCocycle.isTwistedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.isTwistedBundle

#check @TopComb.IsTwistedBundle.mem_translationDomain
/--
info: 'TopComb.IsTwistedBundle.mem_translationDomain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.mem_translationDomain

#check @TopComb.IsTwistedBundle.isotropyCocycle
/--
info: 'TopComb.IsTwistedBundle.isotropyCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isotropyCocycle

#check @TopComb.IsTwistedBundle.isotropyCocycle_smul
/--
info: 'TopComb.IsTwistedBundle.isotropyCocycle_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isotropyCocycle_smul

#check @TopComb.IsTwistedBundle.stabilizer_eq_graph
/--
info: 'TopComb.IsTwistedBundle.stabilizer_eq_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.stabilizer_eq_graph

#check @TopComb.TwistedCocycle.orbitHomeomorph
/--
info: 'TopComb.TwistedCocycle.orbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.orbitHomeomorph

#check @TopComb.IsTwistedBundle.exists_graphHomeomorph
/--
info: 'TopComb.IsTwistedBundle.exists_graphHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_graphHomeomorph

#check @TopComb.TwistedBundle.unitaryConj
/--
info: 'TopComb.TwistedBundle.unitaryConj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.unitaryConj

#check @TopComb.TwistedBundle.unitaryConj_sq
/--
info: 'TopComb.TwistedBundle.unitaryConj_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.unitaryConj_sq

#check @TopComb.TwistedBundle.continuous_unitaryConj
/--
info: 'TopComb.TwistedBundle.continuous_unitaryConj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_unitaryConj

#check @TopComb.TwistedBundle.conjAction
/--
info: 'TopComb.TwistedBundle.conjAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.conjAction

#check @TopComb.TwistedBundle.conjAction_gen
/--
info: 'TopComb.TwistedBundle.conjAction_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.conjAction_gen

#check @TopComb.TwistedBundle.continuous_conjAction
/--
info: 'TopComb.TwistedBundle.continuous_conjAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_conjAction

#check @TopComb.TwistedBundle.isTwistedBundle_conj_iff
/--
info: 'TopComb.TwistedBundle.isTwistedBundle_conj_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isTwistedBundle_conj_iff

#check @TopComb.TwistedBundle.unitaryAction
/--
info: 'TopComb.TwistedBundle.unitaryAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.unitaryAction

#check @TopComb.TwistedBundle.continuousSMul_unitaryAction
/--
info: 'TopComb.TwistedBundle.continuousSMul_unitaryAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuousSMul_unitaryAction

#check @TopComb.TwistedBundle.star_unitary_smul
/--
info: 'TopComb.TwistedBundle.star_unitary_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.star_unitary_smul

#check @TopComb.TwistedBundle.isTwistedBundle_iff_realAssociated
/--
info: 'TopComb.TwistedBundle.isTwistedBundle_iff_realAssociated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isTwistedBundle_iff_realAssociated

#check @TopComb.TwistedBundle.hasNoSmallSubgroups
/--
info: 'TopComb.TwistedBundle.hasNoSmallSubgroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.hasNoSmallSubgroups

#check @TopComb.TwistedBundle.isFiniteDimRealLieGroup
/--
info: 'TopComb.TwistedBundle.isFiniteDimRealLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isFiniteDimRealLieGroup

#check @TopComb.TwistedCocycle.IsLocalObject
/--
info: 'TopComb.TwistedCocycle.IsLocalObject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.IsLocalObject

#check @TopComb.TwistedCocycle.isLocalObject_of_isClosed_graph
/--
info: 'TopComb.TwistedCocycle.isLocalObject_of_isClosed_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.isLocalObject_of_isClosed_graph

#check @TopComb.TwistedCocycle.isLocalObject
/--
info: 'TopComb.TwistedCocycle.isLocalObject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedCocycle.isLocalObject

#check @TopComb.IsTwistedBundle.IsLocallyTrivial
/--
info: 'TopComb.IsTwistedBundle.IsLocallyTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsLocallyTrivial

#check @TopComb.IsTwistedBundle.exists_baseMap
/--
info: 'TopComb.IsTwistedBundle.exists_baseMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_baseMap

#check @TopComb.IsTwistedBundle.isLocallyTrivial
/--
info: 'TopComb.IsTwistedBundle.isLocallyTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isLocallyTrivial

#check @TopComb.TwistedBundle.LocalIndex
/--
info: 'TopComb.TwistedBundle.LocalIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.LocalIndex

#check @TopComb.TwistedBundle.LocalFamily
/--
info: 'TopComb.TwistedBundle.LocalFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.LocalFamily

#check @TopComb.IsTwistedBundle.IsNumerable
/--
info: 'TopComb.IsTwistedBundle.IsNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsNumerable

#check @TopComb.hasEquivariantCharts_of_local_maps
/--
info: 'TopComb.hasEquivariantCharts_of_local_maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_of_local_maps

#check @TopComb.IsTwistedBundle.IsNumerable.isLocallyTrivial
/--
info: 'TopComb.IsTwistedBundle.IsNumerable.isLocallyTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsNumerable.isLocallyTrivial

#check @TopComb.IsTwistedBundle.isNumerable_of_partition
/--
info: 'TopComb.IsTwistedBundle.isNumerable_of_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isNumerable_of_partition

#check @TopComb.IsTwistedBundle.isNumerable_of_localObjects
/--
info: 'TopComb.IsTwistedBundle.isNumerable_of_localObjects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isNumerable_of_localObjects
