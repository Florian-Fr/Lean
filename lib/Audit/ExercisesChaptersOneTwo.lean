module

import TopComb.TransformationGroups.ExercisesIOrbitSpaces
import TopComb.TransformationGroups.ExercisesIInvariantMetric
import TopComb.TransformationGroups.ExercisesIIBundles
import TopComb.TransformationGroups.ExercisesIIFundamentalGroup
import TopComb.TransformationGroups.ExercisesIIMaximalTorus
import TopComb.TransformationGroups.ExercisesIIMapBundle

/-! # Axiom audit of the library: exercises of Chapters I and II

Prints the results for Exercises I.1, I.2, I.4, I.9, I.12, I.13, II.1, II.4, II.5, II.8 and
II.9 of Bredon's *Introduction to Compact Transformation Groups* (quotients by normal subgroups,
the closure operator `A ↦ X^{G_A}`, the topology on orbit types, invariant neighbourhoods and
metrics, fixed cosets and equivariant maps, orders of elements of `π₁(X/G)`, fixed points of a
maximal torus, the bundle of equivariant maps, maps of associated bundles and twisted products)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ExercisesChaptersOneTwo.lean`. -/

#check TopComb.normalQuotientOrbitFun
/-- info: 'TopComb.normalQuotientOrbitFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalQuotientOrbitFun

#check TopComb.normalQuotientOrbitInv
/-- info: 'TopComb.normalQuotientOrbitInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalQuotientOrbitInv

#check TopComb.normalQuotientOrbitHomeomorph
/-- info: 'TopComb.normalQuotientOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalQuotientOrbitHomeomorph

#check TopComb.normalQuotientOrbitHomeomorph_mk
/-- info: 'TopComb.normalQuotientOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalQuotientOrbitHomeomorph_mk

#check TopComb.fixedClosure
/-- info: 'TopComb.fixedClosure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedClosure

#check TopComb.mem_fixedClosure_iff
/-- info: 'TopComb.mem_fixedClosure_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedClosure_iff

#check TopComb.fixingSubgroup_anti
/-- info: 'TopComb.fixingSubgroup_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixingSubgroup_anti

#check TopComb.fixedPoints_anti
/-- info: 'TopComb.fixedPoints_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_anti

#check TopComb.subset_fixedClosure
/-- info: 'TopComb.subset_fixedClosure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subset_fixedClosure

#check TopComb.fixingSubgroup_fixedClosure
/-- info: 'TopComb.fixingSubgroup_fixedClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixingSubgroup_fixedClosure

#check TopComb.fixedClosure_fixedClosure
/-- info: 'TopComb.fixedClosure_fixedClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedClosure_fixedClosure

#check TopComb.fixedClosure_mono
/-- info: 'TopComb.fixedClosure_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedClosure_mono

#check TopComb.union_fixedClosure_subset
/-- info: 'TopComb.union_fixedClosure_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.union_fixedClosure_subset

#check TopComb.fixedClosureOperator
/-- info: 'TopComb.fixedClosureOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedClosureOperator

#check TopComb.fixedClosureOperator_apply
/-- info: 'TopComb.fixedClosureOperator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedClosureOperator_apply

#check TopComb.fixedClosure_union_ne_perm
/-- info: 'TopComb.fixedClosure_union_ne_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedClosure_union_ne_perm

#check TopComb.orbitTypeTopology
/-- info: 'TopComb.orbitTypeTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeTopology

#check TopComb.isClosed_Ici_orbitTypeTopology
/-- info: 'TopComb.isClosed_Ici_orbitTypeTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_Ici_orbitTypeTopology

#check TopComb.le_orbitTypeTopology_iff
/-- info: 'TopComb.le_orbitTypeTopology_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_orbitTypeTopology_iff

#check TopComb.orbitType_mk_le_mk_of_le
/-- info: 'TopComb.orbitType_mk_le_mk_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_le_mk_of_le

#check TopComb.setOf_mk_le_orbitTypeOf
/-- info: 'TopComb.setOf_mk_le_orbitTypeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setOf_mk_le_orbitTypeOf

#check TopComb.continuous_orbitStructure
/-- info: 'TopComb.continuous_orbitStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orbitStructure

#check TopComb.exists_isOpen_invariant_subset
/-- info: 'TopComb.exists_isOpen_invariant_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_invariant_subset

#check TopComb.fixedCosetAct
/-- info: 'TopComb.fixedCosetAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetAct

#check TopComb.fixedCosetAct_mk
/-- info: 'TopComb.fixedCosetAct_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetAct_mk

#check TopComb.continuous_fixedCosetAct
/-- info: 'TopComb.continuous_fixedCosetAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fixedCosetAct

#check TopComb.fixedCosetMap
/-- info: 'TopComb.fixedCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetMap

#check TopComb.fixedCosetMap_mk
/-- info: 'TopComb.fixedCosetMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetMap_mk

#check TopComb.fixedCosetMap_smul
/-- info: 'TopComb.fixedCosetMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetMap_smul

#check TopComb.apply_one_mem_fixedPoints
/-- info: 'TopComb.apply_one_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_one_mem_fixedPoints

#check TopComb.fixedCosetEquivariantMapHomeomorph
/-- info: 'TopComb.fixedCosetEquivariantMapHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetEquivariantMapHomeomorph

#check TopComb.fixedCosetEquivariantMapHomeomorph_apply
/-- info: 'TopComb.fixedCosetEquivariantMapHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetEquivariantMapHomeomorph_apply

#check TopComb.orbitMapOfPoint
/-- info: 'TopComb.orbitMapOfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitMapOfPoint

#check TopComb.orbitMapOfPoint_apply
/-- info: 'TopComb.orbitMapOfPoint_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitMapOfPoint_apply

#check TopComb.continuous_orbitMapOfPoint
/-- info: 'TopComb.continuous_orbitMapOfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orbitMapOfPoint

#check TopComb.orbitMapOfPoint_injective
/-- info: 'TopComb.orbitMapOfPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitMapOfPoint_injective

#check TopComb.isInducing_orbitMapOfPoint
/-- info: 'TopComb.isInducing_orbitMapOfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInducing_orbitMapOfPoint

#check TopComb.invariantMetric
/-- info: 'TopComb.invariantMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantMetric

#check TopComb.dist_invariantMetric
/-- info: 'TopComb.dist_invariantMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_invariantMetric

#check TopComb.invariantMetric_topology_eq
/-- info: 'TopComb.invariantMetric_topology_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantMetric_topology_eq

#check TopComb.dist_comp_mul_right
/-- info: 'TopComb.dist_comp_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_comp_mul_right

#check TopComb.dist_invariantMetric_smul
/-- info: 'TopComb.dist_invariantMetric_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_invariantMetric_smul

#check TopComb.InversionSpace
/-- info: 'TopComb.InversionSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace

#check TopComb.InversionSpace.instMetricSpace
/-- info: 'TopComb.InversionSpace.instMetricSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.instMetricSpace

#check TopComb.InversionSpace.mk
/-- info: 'TopComb.InversionSpace.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.mk

#check TopComb.InversionSpace.val
/-- info: 'TopComb.InversionSpace.val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.val

#check TopComb.InversionSpace.val_pos
/-- info: 'TopComb.InversionSpace.val_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.val_pos

#check TopComb.InversionSpace.dist_eq
/-- info: 'TopComb.InversionSpace.dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.dist_eq

#check TopComb.InversionSpace.ext
/-- info: 'TopComb.InversionSpace.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.ext

#check TopComb.InversionSpace.val_smul
/-- info: 'TopComb.InversionSpace.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.val_smul

#check TopComb.InversionSpace.continuous_val
/-- info: 'TopComb.InversionSpace.continuous_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.continuous_val

#check TopComb.InversionSpace.not_uniformContinuous_smul_neg_one
/-- info: 'TopComb.InversionSpace.not_uniformContinuous_smul_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InversionSpace.not_uniformContinuous_smul_neg_one

#check TopComb.invariantMetric_uniformSpace_ne
/-- info: 'TopComb.invariantMetric_uniformSpace_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantMetric_uniformSpace_ne

#check TopComb.twistedProdFun
/-- info: 'TopComb.twistedProdFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProdFun

#check TopComb.twistedProdFun_mk
/-- info: 'TopComb.twistedProdFun_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProdFun_mk

#check TopComb.twistedProdInv
/-- info: 'TopComb.twistedProdInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProdInv

#check TopComb.twistedProdHomeomorph
/-- info: 'TopComb.twistedProdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProdHomeomorph

#check TopComb.twistedProdHomeomorph_mk
/-- info: 'TopComb.twistedProdHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProdHomeomorph_mk

#check TopComb.twistedProdHomeomorph_smul
/-- info: 'TopComb.twistedProdHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProdHomeomorph_smul

#check TopComb.ProductMapOver
/-- info: 'TopComb.ProductMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductMapOver

#check TopComb.BalancedMapOver
/-- info: 'TopComb.BalancedMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedMapOver

#check TopComb.mk_smul_smul
/-- info: 'TopComb.mk_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_smul_smul

#check TopComb.balancedMapOfProductMap
/-- info: 'TopComb.balancedMapOfProductMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedMapOfProductMap

#check TopComb.balancedMapOfProductMap_mk
/-- info: 'TopComb.balancedMapOfProductMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedMapOfProductMap_mk

#check TopComb.HasEquivariantCharts.orbitMapOfProductMap
/-- info: 'TopComb.HasEquivariantCharts.orbitMapOfProductMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.orbitMapOfProductMap

#check TopComb.HasEquivariantCharts.orbitMapOfProductMap_mk
/-- info: 'TopComb.HasEquivariantCharts.orbitMapOfProductMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.orbitMapOfProductMap_mk

#check TopComb.HasEquivariantCharts.productMapCoord
/-- info: 'TopComb.HasEquivariantCharts.productMapCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.productMapCoord

#check TopComb.HasEquivariantCharts.mk_productMapCoord
/-- info: 'TopComb.HasEquivariantCharts.mk_productMapCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.mk_productMapCoord

#check TopComb.HasEquivariantCharts.continuous_productMapCoord
/-- info: 'TopComb.HasEquivariantCharts.continuous_productMapCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.continuous_productMapCoord

#check TopComb.HasEquivariantCharts.productMapOfOrbitMap
/-- info: 'TopComb.HasEquivariantCharts.productMapOfOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.productMapOfOrbitMap

#check TopComb.HasEquivariantCharts.productMapEquivMapOver
/-- info: 'TopComb.HasEquivariantCharts.productMapEquivMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.productMapEquivMapOver

#check TopComb.HasEquivariantCharts.productMapEquivMapOver_apply
/-- info: 'TopComb.HasEquivariantCharts.productMapEquivMapOver_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.productMapEquivMapOver_apply

#check TopComb.MapG
/-- info: 'TopComb.MapG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapG

#check TopComb.MapG.continuous_toMap
/-- info: 'TopComb.MapG.continuous_toMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapG.continuous_toMap

#check TopComb.MapG.continuous_mk
/-- info: 'TopComb.MapG.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapG.continuous_mk

#check TopComb.MapG.smul_toMap_apply
/-- info: 'TopComb.MapG.smul_toMap_apply' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapG.smul_toMap_apply

#check TopComb.familyOfProductMap
/-- info: 'TopComb.familyOfProductMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyOfProductMap

#check TopComb.familyOfProductMap_apply
/-- info: 'TopComb.familyOfProductMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyOfProductMap_apply

#check TopComb.productMapEquivFamily
/-- info: 'TopComb.productMapEquivFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productMapEquivFamily

#check TopComb.productMapEquivFamily_apply
/-- info: 'TopComb.productMapEquivFamily_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productMapEquivFamily_apply

#check TopComb.orbitSurj
/-- info: 'TopComb.orbitSurj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSurj

#check TopComb.continuous_orbitSurj
/-- info: 'TopComb.continuous_orbitSurj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orbitSurj

#check TopComb.surjective_orbitSurj
/-- info: 'TopComb.surjective_orbitSurj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_orbitSurj

#check TopComb.locallyPathConnectedSpace_orbit
/-- info: 'TopComb.locallyPathConnectedSpace_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyPathConnectedSpace_orbit

#check TopComb.finite_connectedComponents_orbit
/-- info: 'TopComb.finite_connectedComponents_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_connectedComponents_orbit

#check TopComb.pow_sub_smul_mem_connectedComponent
/-- info: 'TopComb.pow_sub_smul_mem_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_sub_smul_mem_connectedComponent

#check TopComb.exists_pow_mem_range_of_card_connectedComponents
/-- info: 'TopComb.exists_pow_mem_range_of_card_connectedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_mem_range_of_card_connectedComponents

#check TopComb.orderOf_le_of_card_connectedComponents_orbit
/-- info: 'TopComb.orderOf_le_of_card_connectedComponents_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderOf_le_of_card_connectedComponents_orbit

#check TopComb.subgroupQuotientIncl
/-- info: 'TopComb.subgroupQuotientIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupQuotientIncl

#check TopComb.subgroupQuotientIncl_mk
/-- info: 'TopComb.subgroupQuotientIncl_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupQuotientIncl_mk

#check TopComb.subgroupQuotientIncl_injective
/-- info: 'TopComb.subgroupQuotientIncl_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupQuotientIncl_injective

#check TopComb.continuous_subgroupQuotientIncl
/-- info: 'TopComb.continuous_subgroupQuotientIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_subgroupQuotientIncl

#check TopComb.isClosedEmbedding_subgroupQuotientIncl
/-- info: 'TopComb.isClosedEmbedding_subgroupQuotientIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_subgroupQuotientIncl

#check TopComb.exists_mem_mul_mem_normalizer_of_fixed
/-- info: 'TopComb.exists_mem_mul_mem_normalizer_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_mul_mem_normalizer_of_fixed

#check TopComb.exists_mem_normalizer_smul_eq
/-- info: 'TopComb.exists_mem_normalizer_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_normalizer_smul_eq

#check TopComb.exists_smul_mem_fixedTorus
/-- info: 'TopComb.exists_smul_mem_fixedTorus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_mem_fixedTorus

#check TopComb.exists_local_stabilizer_conj
/-- info: 'TopComb.exists_local_stabilizer_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_local_stabilizer_conj

#check TopComb.inv_smul_mem_fixedTorus
/-- info: 'TopComb.inv_smul_mem_fixedTorus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_smul_mem_fixedTorus

#check TopComb.torusChartFun
/-- info: 'TopComb.torusChartFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusChartFun

#check TopComb.torusChartFun_mk
/-- info: 'TopComb.torusChartFun_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusChartFun_mk

#check TopComb.twistedSMul_torusChartFun
/-- info: 'TopComb.twistedSMul_torusChartFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedSMul_torusChartFun

#check TopComb.torusChartFun_mem
/-- info: 'TopComb.torusChartFun_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusChartFun_mem

#check TopComb.twistedProj_torusChartFun
/-- info: 'TopComb.twistedProj_torusChartFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProj_torusChartFun

#check TopComb.continuous_torusChartFun
/-- info: 'TopComb.continuous_torusChartFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_torusChartFun

#check TopComb.exists_subgroupQuotientIncl_eq
/-- info: 'TopComb.exists_subgroupQuotientIncl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subgroupQuotientIncl_eq

#check TopComb.eq_of_twistedProj_eq_of_twistedSMul_eq
/-- info: 'TopComb.eq_of_twistedProj_eq_of_twistedSMul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_twistedProj_eq_of_twistedSMul_eq

#check TopComb.torusChartHomeomorph
/-- info: 'TopComb.torusChartHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusChartHomeomorph

#check TopComb.torusBundleChart
/-- info: 'TopComb.torusBundleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusBundleChart

#check TopComb.exists_bundleChart_twistedSMul_fixedTorus
/-- info: 'TopComb.exists_bundleChart_twistedSMul_fixedTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bundleChart_twistedSMul_fixedTorus

#check TopComb.surjective_twistedSMul_fixedTorus
/-- info: 'TopComb.surjective_twistedSMul_fixedTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_twistedSMul_fixedTorus

#check TopComb.fixedTorusOrbitMap
/-- info: 'TopComb.fixedTorusOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTorusOrbitMap

#check TopComb.fixedTorusOrbitMap_mk
/-- info: 'TopComb.fixedTorusOrbitMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTorusOrbitMap_mk

#check TopComb.continuous_fixedTorusOrbitMap
/-- info: 'TopComb.continuous_fixedTorusOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fixedTorusOrbitMap

#check TopComb.isClosedMap_fixedTorusOrbitMap
/-- info: 'TopComb.isClosedMap_fixedTorusOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedMap_fixedTorusOrbitMap

#check TopComb.isHomeomorph_fixedTorusOrbitMap
/-- info: 'TopComb.isHomeomorph_fixedTorusOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_fixedTorusOrbitMap

#check TopComb.fixedTorusOrbitHomeomorph
/-- info: 'TopComb.fixedTorusOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTorusOrbitHomeomorph

#check TopComb.fixedTorusOrbitHomeomorph_mk
/-- info: 'TopComb.fixedTorusOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedTorusOrbitHomeomorph_mk

#check TopComb.fixedCosetEquivariantMapsHomeomorph
/-- info: 'TopComb.fixedCosetEquivariantMapsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetEquivariantMapsHomeomorph

#check TopComb.coe_fixedCosetEquivariantMapsHomeomorph_symm
/-- info: 'TopComb.coe_fixedCosetEquivariantMapsHomeomorph_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_fixedCosetEquivariantMapsHomeomorph_symm

#check TopComb.fixedCosetEquivariantMapsHomeomorph_apply
/-- info: 'TopComb.fixedCosetEquivariantMapsHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetEquivariantMapsHomeomorph_apply

#check TopComb.fixedCosetMulAction
/-- info: 'TopComb.fixedCosetMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetMulAction

#check TopComb.fixedCosetMulAction_smul_def
/-- info: 'TopComb.fixedCosetMulAction_smul_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetMulAction_smul_def

#check TopComb.coe_fixedCosetMulAction_smul
/-- info: 'TopComb.coe_fixedCosetMulAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_fixedCosetMulAction_smul

#check TopComb.fixedCosetEquivariantMapsHomeomorph_smul
/-- info: 'TopComb.fixedCosetEquivariantMapsHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetEquivariantMapsHomeomorph_smul

#check TopComb.fixedCosetEquivariantMapsHomeomorph_symm_smul
/-- info: 'TopComb.fixedCosetEquivariantMapsHomeomorph_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosetEquivariantMapsHomeomorph_symm_smul

#check TopComb.continuousSMul_fixedCosetMulAction
/-- info: 'TopComb.continuousSMul_fixedCosetMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_fixedCosetMulAction

#check TopComb.isStructureBundle_mapBundle
/-- info: 'TopComb.isStructureBundle_mapBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_mapBundle

#check TopComb.equivariantFamilyEquivFixed
/-- info: 'TopComb.equivariantFamilyEquivFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantFamilyEquivFixed

#check TopComb.mapBundleSectionEquiv
/-- info: 'TopComb.mapBundleSectionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapBundleSectionEquiv

#check TopComb.mapBundleSectionEquiv_apply
/-- info: 'TopComb.mapBundleSectionEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapBundleSectionEquiv_apply
