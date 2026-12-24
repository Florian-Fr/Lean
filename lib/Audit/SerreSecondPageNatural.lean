module

import TopComb.SerreSecondPageNatural.BaseModule
import TopComb.SerreSecondPageNatural.BorelLocalPages
import TopComb.SerreSecondPageNatural.BorelLocalProducts
import TopComb.SerreSecondPageNatural.BorelNaturality
import TopComb.SerreSecondPageNatural.BorelProducts
import TopComb.SerreSecondPageNatural.ComponentSystem
import TopComb.SerreSecondPageNatural.CosimplicialNormalization
import TopComb.SerreSecondPageNatural.DiscretePages
import TopComb.SerreSecondPageNatural.FiberMaps
import TopComb.SerreSecondPageNatural.FilteredMaps
import TopComb.SerreSecondPageNatural.FilteredProducts
import TopComb.SerreSecondPageNatural.FundamentalGroup
import TopComb.SerreSecondPageNatural.LocalCochains
import TopComb.SerreSecondPageNatural.LocalPageProducts
import TopComb.SerreSecondPageNatural.LocalPages
import TopComb.SerreSecondPageNatural.LocalProducts
import TopComb.SerreSecondPageNatural.PageMaps
import TopComb.SerreSecondPageNatural.ProductMaps
import TopComb.SerreSecondPageNatural.SecondPageProducts
import TopComb.SerreSecondPageNatural.ShuffleProducts

#check @TopComb.linearDesc
/--
info: 'TopComb.linearDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearDesc

#check @TopComb.linearDesc_apply
/--
info: 'TopComb.linearDesc_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearDesc_apply

#check @TopComb.one_le_cast
/--
info: 'TopComb.one_le_cast' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_le_cast

#check @TopComb.notMem_pairSub_pair
/--
info: 'TopComb.notMem_pairSub_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_pairSub_pair

#check @TopComb.moduleCobd_eq_simplexCobd
/--
info: 'TopComb.moduleCobd_eq_simplexCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleCobd_eq_simplexCobd

#check @TopComb.vanishesOn_of_isNormalizedValue
/--
info: 'TopComb.vanishesOn_of_isNormalizedValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishesOn_of_isNormalizedValue

#check @TopComb.baseCochain
/--
info: 'TopComb.baseCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseCochain

#check @TopComb.baseClass
/--
info: 'TopComb.baseClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseClass

#check @TopComb.baseClass_normalizedClass
/--
info: 'TopComb.baseClass_normalizedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseClass_normalizedClass

#check @TopComb.baseProductMaps
/--
info: 'TopComb.baseProductMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProductMaps

#check @TopComb.baseProductMaps_isOver
/--
info: 'TopComb.baseProductMaps_isOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProductMaps_isOver

#check @TopComb.baseAction
/--
info: 'TopComb.baseAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseAction

#check @TopComb.baseProduct_mem
/--
info: 'TopComb.baseProduct_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProduct_mem

#check @TopComb.baseAction_filteredPageClass
/--
info: 'TopComb.baseAction_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseAction_filteredPageClass

#check @TopComb.page_d_baseAction
/--
info: 'TopComb.page_d_baseAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.page_d_baseAction

#check @TopComb.skeletalSequenceMap_baseAction
/--
info: 'TopComb.skeletalSequenceMap_baseAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalSequenceMap_baseAction

#check @TopComb.diagonalProduct
/--
info: 'TopComb.diagonalProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalProduct

#check @TopComb.baseAction_singularCup
/--
info: 'TopComb.baseAction_singularCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseAction_singularCup

#check @TopComb.oneCocycle
/--
info: 'TopComb.oneCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneCocycle

#check @TopComb.normalizedClass_oneCocycle
/--
info: 'TopComb.normalizedClass_oneCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizedClass_oneCocycle

#check @TopComb.baseAction_one
/--
info: 'TopComb.baseAction_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseAction_one

#check @TopComb.shuffleSum_right_zero
/--
info: 'TopComb.shuffleSum_right_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleSum_right_zero

#check @TopComb.baseChart
/--
info: 'TopComb.baseChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseChart

#check @TopComb.pointProduct
/--
info: 'TopComb.pointProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointProduct

#check @TopComb.relProduct_valueClass_baseChart
/--
info: 'TopComb.relProduct_valueClass_baseChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relProduct_valueClass_baseChart

#check @TopComb.ChartSystem.isProduct_baseChart
/--
info: 'TopComb.ChartSystem.isProduct_baseChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.isProduct_baseChart

#check @TopComb.ChartSystem.valueClass_baseAction
/--
info: 'TopComb.ChartSystem.valueClass_baseAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_baseAction

#check @TopComb.ChartSystem.moduleSecondPageEquiv_baseAction
/--
info: 'TopComb.ChartSystem.moduleSecondPageEquiv_baseAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.moduleSecondPageEquiv_baseAction

#check @TopComb.JoinBorel.valueClass_borelChart_smul
/--
info: 'TopComb.JoinBorel.valueClass_borelChart_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.valueClass_borelChart_smul

#check @TopComb.JoinBorel.pairCohomologySystem
/--
info: 'TopComb.JoinBorel.pairCohomologySystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pairCohomologySystem

#check @TopComb.JoinBorel.initialPoint
/--
info: 'TopComb.JoinBorel.initialPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.initialPoint

#check @TopComb.JoinBorel.initialPoint_eq
/--
info: 'TopComb.JoinBorel.initialPoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.initialPoint_eq

#check @TopComb.JoinBorel.mk_initialPoint
/--
info: 'TopComb.JoinBorel.mk_initialPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mk_initialPoint

#check @TopComb.JoinBorel.pairCohomologyValues
/--
info: 'TopComb.JoinBorel.pairCohomologyValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pairCohomologyValues

#check @TopComb.JoinBorel.localPageEquiv
/--
info: 'TopComb.JoinBorel.localPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localPageEquiv

#check @TopComb.JoinBorel.pairCohomologySystemMap
/--
info: 'TopComb.JoinBorel.pairCohomologySystemMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pairCohomologySystemMap

#check @TopComb.JoinBorel.localPageEquiv_naturality
/--
info: 'TopComb.JoinBorel.localPageEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localPageEquiv_naturality

#check @TopComb.JoinBorel.fibreFunctionsPairing
/--
info: 'TopComb.JoinBorel.fibreFunctionsPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreFunctionsPairing

#check @TopComb.JoinBorel.fibreEval_fibreFunctionsPairing
/--
info: 'TopComb.JoinBorel.fibreEval_fibreFunctionsPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_fibreFunctionsPairing

#check @TopComb.JoinBorel.componentSystemPairing
/--
info: 'TopComb.JoinBorel.componentSystemPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentSystemPairing

#check @TopComb.JoinBorel.fibrePairing_componentSystemPairing
/--
info: 'TopComb.JoinBorel.fibrePairing_componentSystemPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibrePairing_componentSystemPairing

#check @TopComb.JoinBorel.smulPairMap_comp_toSSet
/--
info: 'TopComb.JoinBorel.smulPairMap_comp_toSSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.smulPairMap_comp_toSSet

#check @TopComb.JoinBorel.pairCohomologyProduct_componentRepresentation
/--
info: 'TopComb.JoinBorel.pairCohomologyProduct_componentRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pairCohomologyProduct_componentRepresentation

#check @TopComb.JoinBorel.pairCohomologySystemPairing
/--
info: 'TopComb.JoinBorel.pairCohomologySystemPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pairCohomologySystemPairing

#check @TopComb.JoinBorel.localPageEquiv_serreProduct
/--
info: 'TopComb.JoinBorel.localPageEquiv_serreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localPageEquiv_serreProduct

#check @TopComb.JoinBorel.induced_comp_induced
/--
info: 'TopComb.JoinBorel.induced_comp_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.induced_comp_induced

#check @TopComb.JoinBorel.serreSequenceMap_serreProduct
/--
info: 'TopComb.JoinBorel.serreSequenceMap_serreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.serreSequenceMap_serreProduct

#check @TopComb.JoinBorel.localPageEquiv_classifyingAction
/--
info: 'TopComb.JoinBorel.localPageEquiv_classifyingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localPageEquiv_classifyingAction

#check @TopComb.JoinBorel.componentSystemTrivialIso
/--
info: 'TopComb.JoinBorel.componentSystemTrivialIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentSystemTrivialIso

#check @TopComb.JoinBorel.componentSystemTrivialIso_hom_app
/--
info: 'TopComb.JoinBorel.componentSystemTrivialIso_hom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentSystemTrivialIso_hom_app

#check @TopComb.JoinBorel.componentRepresentation_eq_self
/--
info: 'TopComb.JoinBorel.componentRepresentation_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentRepresentation_eq_self

#check @TopComb.JoinBorel.localPageEquiv_trivial
/--
info: 'TopComb.JoinBorel.localPageEquiv_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localPageEquiv_trivial

#check @TopComb.JoinBorel.singularInduced
/--
info: 'TopComb.JoinBorel.singularInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularInduced

#check @TopComb.JoinBorel.singularFibreMap
/--
info: 'TopComb.JoinBorel.singularFibreMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularFibreMap

#check @TopComb.JoinBorel.singularInduced_proj
/--
info: 'TopComb.JoinBorel.singularInduced_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularInduced_proj

#check @TopComb.JoinBorel.borelChart_singularInduced
/--
info: 'TopComb.JoinBorel.borelChart_singularInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.borelChart_singularInduced

#check @TopComb.JoinBorel.serreSequenceMap
/--
info: 'TopComb.JoinBorel.serreSequenceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.serreSequenceMap

#check @TopComb.JoinBorel.serreSequenceMap_filteredPageClass
/--
info: 'TopComb.JoinBorel.serreSequenceMap_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.serreSequenceMap_filteredPageClass

#check @TopComb.JoinBorel.trivialPageEquiv
/--
info: 'TopComb.JoinBorel.trivialPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialPageEquiv

#check @TopComb.JoinBorel.trivialPageEquiv_naturality
/--
info: 'TopComb.JoinBorel.trivialPageEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialPageEquiv_naturality

#check @TopComb.JoinBorel.connectedPageEquiv
/--
info: 'TopComb.JoinBorel.connectedPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.connectedPageEquiv

#check @TopComb.JoinBorel.connectedPageEquiv_naturality
/--
info: 'TopComb.JoinBorel.connectedPageEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.connectedPageEquiv_naturality

#check @TopComb.isClassOfValues_singularCohomologyπ
/--
info: 'TopComb.isClassOfValues_singularCohomologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClassOfValues_singularCohomologyπ

#check @TopComb.relProduct_eq_pullbackCup
/--
info: 'TopComb.relProduct_eq_pullbackCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relProduct_eq_pullbackCup

#check @TopComb.JoinBorel.borelProductMaps
/--
info: 'TopComb.JoinBorel.borelProductMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.borelProductMaps

#check @TopComb.JoinBorel.borelProductMaps_isOver
/--
info: 'TopComb.JoinBorel.borelProductMaps_isOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.borelProductMaps_isOver

#check @TopComb.JoinBorel.toSSet_map_mem_pairSub
/--
info: 'TopComb.JoinBorel.toSSet_map_mem_pairSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toSSet_map_mem_pairSub

#check @TopComb.JoinBorel.fibreProductMaps
/--
info: 'TopComb.JoinBorel.fibreProductMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreProductMaps

#check @TopComb.JoinBorel.borelChart_induced
/--
info: 'TopComb.JoinBorel.borelChart_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.borelChart_induced

#check @TopComb.JoinBorel.chartSystem_isProduct
/--
info: 'TopComb.JoinBorel.chartSystem_isProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.chartSystem_isProduct

#check @TopComb.JoinBorel.serreProduct
/--
info: 'TopComb.JoinBorel.serreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.serreProduct

#check @TopComb.JoinBorel.serreProduct_filteredPageClass
/--
info: 'TopComb.JoinBorel.serreProduct_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.serreProduct_filteredPageClass

#check @TopComb.JoinBorel.page_d_serreProduct
/--
info: 'TopComb.JoinBorel.page_d_serreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.page_d_serreProduct

#check @TopComb.JoinBorel.pairCohomologyProduct
/--
info: 'TopComb.JoinBorel.pairCohomologyProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pairCohomologyProduct

#check @TopComb.JoinBorel.pairCohomologyPairing
/--
info: 'TopComb.JoinBorel.pairCohomologyPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pairCohomologyPairing

#check @TopComb.JoinBorel.pairCohomologyProduct_eq_pullbackCup
/--
info: 'TopComb.JoinBorel.pairCohomologyProduct_eq_pullbackCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pairCohomologyProduct_eq_pullbackCup

#check @TopComb.JoinBorel.trivialPageEquiv_serreProduct
/--
info: 'TopComb.JoinBorel.trivialPageEquiv_serreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialPageEquiv_serreProduct

#check @TopComb.JoinBorel.classifyingAction
/--
info: 'TopComb.JoinBorel.classifyingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.classifyingAction

#check @TopComb.JoinBorel.classifyingAction_cup
/--
info: 'TopComb.JoinBorel.classifyingAction_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.classifyingAction_cup

#check @TopComb.JoinBorel.classifyingAction_one
/--
info: 'TopComb.JoinBorel.classifyingAction_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.classifyingAction_one

#check @TopComb.JoinBorel.page_d_classifyingAction
/--
info: 'TopComb.JoinBorel.page_d_classifyingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.page_d_classifyingAction

#check @TopComb.JoinBorel.serreSequenceMap_classifyingAction
/--
info: 'TopComb.JoinBorel.serreSequenceMap_classifyingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.serreSequenceMap_classifyingAction

#check @TopComb.JoinBorel.trivialPageEquiv_classifyingAction
/--
info: 'TopComb.JoinBorel.trivialPageEquiv_classifyingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialPageEquiv_classifyingAction

#check @TopComb.JoinBorel.eq_one_of_smul_eq_self
/--
info: 'TopComb.JoinBorel.eq_one_of_smul_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.eq_one_of_smul_eq_self

#check @TopComb.JoinBorel.mk_eq_of_joined
/--
info: 'TopComb.JoinBorel.mk_eq_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mk_eq_of_joined

#check @TopComb.JoinBorel.fibreFunctions
/--
info: 'TopComb.JoinBorel.fibreFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreFunctions

#check @TopComb.JoinBorel.fibreEvalHom
/--
info: 'TopComb.JoinBorel.fibreEvalHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEvalHom

#check @TopComb.JoinBorel.bijective_fibreEvalHom
/--
info: 'TopComb.JoinBorel.bijective_fibreEvalHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_fibreEvalHom

#check @TopComb.JoinBorel.fibreEval
/--
info: 'TopComb.JoinBorel.fibreEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval

#check @TopComb.JoinBorel.fibreEval_apply
/--
info: 'TopComb.JoinBorel.fibreEval_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_apply

#check @TopComb.JoinBorel.fibreEval_smul
/--
info: 'TopComb.JoinBorel.fibreEval_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_smul

#check @TopComb.JoinBorel.exists_component
/--
info: 'TopComb.JoinBorel.exists_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_component

#check @TopComb.JoinBorel.fibreEval_eq_of_lifts
/--
info: 'TopComb.JoinBorel.fibreEval_eq_of_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_eq_of_lifts

#check @TopComb.JoinBorel.fibreEval_eq_of_const
/--
info: 'TopComb.JoinBorel.fibreEval_eq_of_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_eq_of_const

#check @TopComb.JoinBorel.fibreEval_eq_of_homotopic
/--
info: 'TopComb.JoinBorel.fibreEval_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_eq_of_homotopic

#check @TopComb.JoinBorel.exists_transport
/--
info: 'TopComb.JoinBorel.exists_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_transport

#check @TopComb.JoinBorel.fibreTransport
/--
info: 'TopComb.JoinBorel.fibreTransport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreTransport

#check @TopComb.JoinBorel.fibreEval_fibreTransport
/--
info: 'TopComb.JoinBorel.fibreEval_fibreTransport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_fibreTransport

#check @TopComb.JoinBorel.exists_lift_path
/--
info: 'TopComb.JoinBorel.exists_lift_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_lift_path

#check @TopComb.JoinBorel.componentSystem
/--
info: 'TopComb.JoinBorel.componentSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentSystem

#check @TopComb.JoinBorel.componentSystem_map_apply
/--
info: 'TopComb.JoinBorel.componentSystem_map_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentSystem_map_apply

#check @TopComb.JoinBorel.fibreEval_componentSystem_map
/--
info: 'TopComb.JoinBorel.fibreEval_componentSystem_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_componentSystem_map

#check @TopComb.JoinBorel.exists_path_smul
/--
info: 'TopComb.JoinBorel.exists_path_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_path_smul

#check @TopComb.JoinBorel.fibreEval_componentSystem_loop
/--
info: 'TopComb.JoinBorel.fibreEval_componentSystem_loop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_componentSystem_loop

#check @TopComb.JoinBorel.fibreFunctionsMap
/--
info: 'TopComb.JoinBorel.fibreFunctionsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreFunctionsMap

#check @TopComb.JoinBorel.fibreEval_fibreFunctionsMap
/--
info: 'TopComb.JoinBorel.fibreEval_fibreFunctionsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_fibreFunctionsMap

#check @TopComb.JoinBorel.componentSystemMap
/--
info: 'TopComb.JoinBorel.componentSystemMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentSystemMap

#check @TopComb.JoinBorel.componentSystemMap_app_apply
/--
info: 'TopComb.JoinBorel.componentSystemMap_app_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentSystemMap_app_apply

#check @TopComb.opSimplicial
/--
info: 'TopComb.opSimplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.opSimplicial

#check @TopComb.conormalization
/--
info: 'TopComb.conormalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conormalization

#check @TopComb.conormalization_zero
/--
info: 'TopComb.conormalization_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conormalization_zero

#check @TopComb.conormalization_σ
/--
info: 'TopComb.conormalization_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conormalization_σ

#check @TopComb.conormalization_objD
/--
info: 'TopComb.conormalization_objD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conormalization_objD

#check @TopComb.comp_conormalization
/--
info: 'TopComb.comp_conormalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comp_conormalization

#check @TopComb.exists_conormalization_homotopy
/--
info: 'TopComb.exists_conormalization_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_conormalization_homotopy

#check @TopComb.IsConormal
/--
info: 'TopComb.IsConormal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConormal

#check @TopComb.isConormal_succ
/--
info: 'TopComb.isConormal_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConormal_succ

#check @TopComb.isConormal_conormalization
/--
info: 'TopComb.isConormal_conormalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConormal_conormalization

#check @TopComb.conormalization_eq
/--
info: 'TopComb.conormalization_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conormalization_eq

#check @TopComb.objD_conormalization
/--
info: 'TopComb.objD_conormalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.objD_conormalization

#check @TopComb.exists_normalized_sub_eq
/--
info: 'TopComb.exists_normalized_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalized_sub_eq

#check @TopComb.exists_normalized_objD_eq
/--
info: 'TopComb.exists_normalized_objD_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalized_objD_eq

#check @TopComb.equivariantCochainsMap
/--
info: 'TopComb.equivariantCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantCochainsMap

#check @TopComb.equivariantCochainsMap_apply
/--
info: 'TopComb.equivariantCochainsMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantCochainsMap_apply

#check @TopComb.equivariantCoboundary_equivariantCochainsMap
/--
info: 'TopComb.equivariantCoboundary_equivariantCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantCoboundary_equivariantCochainsMap

#check @TopComb.equivariantCochainComplexMap
/--
info: 'TopComb.equivariantCochainComplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantCochainComplexMap

#check @TopComb.equivariantCohomologyIso_hom_naturality
/--
info: 'TopComb.equivariantCohomologyIso_hom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantCohomologyIso_hom_naturality

#check @TopComb.serrePageClass
/--
info: 'TopComb.serrePageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.serrePageClass

#check @TopComb.exists_equiv_serrePageClass
/--
info: 'TopComb.exists_equiv_serrePageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equiv_serrePageClass

#check @TopComb.secondPageEquiv
/--
info: 'TopComb.secondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondPageEquiv

#check @TopComb.secondPageEquiv_serrePageClass
/--
info: 'TopComb.secondPageEquiv_serrePageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondPageEquiv_serrePageClass

#check @TopComb.localSecondPageEquiv
/--
info: 'TopComb.localSecondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localSecondPageEquiv

#check @TopComb.trivialSecondPageEquiv
/--
info: 'TopComb.trivialSecondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialSecondPageEquiv

#check @TopComb.smulPairMap_fiberInducedMap
/--
info: 'TopComb.smulPairMap_fiberInducedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulPairMap_fiberInducedMap

#check @TopComb.pairRepMap
/--
info: 'TopComb.pairRepMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairRepMap

#check @TopComb.pairRepMap_apply
/--
info: 'TopComb.pairRepMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairRepMap_apply

#check @TopComb.serreMap
/--
info: 'TopComb.serreMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.serreMap

#check @TopComb.serrePull
/--
info: 'TopComb.serrePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.serrePull

#check @TopComb.serreMap_serrePageClass
/--
info: 'TopComb.serreMap_serrePageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.serreMap_serrePageClass

#check @TopComb.firstPageValue_serrePull
/--
info: 'TopComb.firstPageValue_serrePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstPageValue_serrePull

#check @TopComb.secondPageValue_serrePull
/--
info: 'TopComb.secondPageValue_serrePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondPageValue_serrePull

#check @TopComb.secondPageEquiv_naturality
/--
info: 'TopComb.secondPageEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondPageEquiv_naturality

#check @TopComb.cohomologySystemMap
/--
info: 'TopComb.cohomologySystemMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologySystemMap

#check @TopComb.localSecondPageEquiv_naturality
/--
info: 'TopComb.localSecondPageEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localSecondPageEquiv_naturality

#check @TopComb.iso_inv_apply_of_hom_comp
/--
info: 'TopComb.iso_inv_apply_of_hom_comp' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iso_inv_apply_of_hom_comp

#check @TopComb.eqToHom_repOf_apply
/--
info: 'TopComb.eqToHom_repOf_apply' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqToHom_repOf_apply

#check @TopComb.eqToHom_groupCohomology_naturality
/--
info: 'TopComb.eqToHom_groupCohomology_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqToHom_groupCohomology_naturality

#check @TopComb.groupCohomologyPairRepIso_naturality
/--
info: 'TopComb.groupCohomologyPairRepIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupCohomologyPairRepIso_naturality

#check @TopComb.trivialSecondPageEquiv_naturality
/--
info: 'TopComb.trivialSecondPageEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialSecondPageEquiv_naturality

#check @TopComb.balancedFiberMap
/--
info: 'TopComb.balancedFiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedFiberMap

#check @TopComb.balancedFiberMap_mk
/--
info: 'TopComb.balancedFiberMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedFiberMap_mk

#check @TopComb.balancedFiberMap_naturality
/--
info: 'TopComb.balancedFiberMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedFiberMap_naturality

#check @TopComb.mapsTo_balancedFiberMap_fiberSub
/--
info: 'TopComb.mapsTo_balancedFiberMap_fiberSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsTo_balancedFiberMap_fiberSub

#check @TopComb.mapsTo_balancedFiberMap_baseSub
/--
info: 'TopComb.mapsTo_balancedFiberMap_baseSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsTo_balancedFiberMap_baseSub

#check @TopComb.balancedPairMap
/--
info: 'TopComb.balancedPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedPairMap

#check @TopComb.balancedChainsMap
/--
info: 'TopComb.balancedChainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedChainsMap

#check @TopComb.cochainFiber
/--
info: 'TopComb.cochainFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochainFiber

#check @TopComb.cochainFiber_d
/--
info: 'TopComb.cochainFiber_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochainFiber_d

#check @TopComb.cochainFiber_pull
/--
info: 'TopComb.cochainFiber_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochainFiber_pull

#check @TopComb.d_cochainFiber_eq_zero
/--
info: 'TopComb.d_cochainFiber_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_cochainFiber_eq_zero

#check @TopComb.balancedInducedApp
/--
info: 'TopComb.balancedInducedApp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedInducedApp

#check @TopComb.balancedInducedApp_class
/--
info: 'TopComb.balancedInducedApp_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedInducedApp_class

#check @TopComb.balancedInducedApp_pull
/--
info: 'TopComb.balancedInducedApp_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedInducedApp_pull

#check @TopComb.balancedInducedApp_cobd
/--
info: 'TopComb.balancedInducedApp_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedInducedApp_cobd

#check @TopComb.balancedInduced
/--
info: 'TopComb.balancedInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedInduced

#check @TopComb.balancedInduced_class
/--
info: 'TopComb.balancedInduced_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedInduced_class

#check @TopComb.fiberInducedMap
/--
info: 'TopComb.fiberInducedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberInducedMap

#check @TopComb.pairCohomologyMap
/--
info: 'TopComb.pairCohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairCohomologyMap

#check @TopComb.cochainToPair_fiber
/--
info: 'TopComb.cochainToPair_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochainToPair_fiber

#check @TopComb.fiberPairMap_balancedFiberMap
/--
info: 'TopComb.fiberPairMap_balancedFiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberPairMap_balancedFiberMap

#check @TopComb.fiberRes_balancedInduced
/--
info: 'TopComb.fiberRes_balancedInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberRes_balancedInduced

#check @TopComb.mapsTo_borelMap_borelRange
/--
info: 'TopComb.mapsTo_borelMap_borelRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapsTo_borelMap_borelRange

#check @TopComb.borelInducedPair
/--
info: 'TopComb.borelInducedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelInducedPair

#check @TopComb.borelCochainsMap
/--
info: 'TopComb.borelCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelCochainsMap

#check @TopComb.universalCochain_eq_of_comp
/--
info: 'TopComb.universalCochain_eq_of_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.universalCochain_eq_of_comp

#check @TopComb.borelMap_eq_balancedFiberMap
/--
info: 'TopComb.borelMap_eq_balancedFiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelMap_eq_balancedFiberMap

#check @TopComb.borelInducedPair_comp_union
/--
info: 'TopComb.borelInducedPair_comp_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelInducedPair_comp_union

#check @TopComb.universalCochain_borelCochainsMap
/--
info: 'TopComb.universalCochain_borelCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.universalCochain_borelCochainsMap

#check @TopComb.res_borelCochainsMap_eq_zero
/--
info: 'TopComb.res_borelCochainsMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.res_borelCochainsMap_eq_zero

#check @TopComb.relCochain_borelCochainsMap
/--
info: 'TopComb.relCochain_borelCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relCochain_borelCochainsMap

#check @TopComb.res_d_borelCochainsMap_eq_zero
/--
info: 'TopComb.res_d_borelCochainsMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.res_d_borelCochainsMap_eq_zero

#check @TopComb.cellClassOf_borelCochainsMap
/--
info: 'TopComb.cellClassOf_borelCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellClassOf_borelCochainsMap

#check @TopComb.cellValue_borelCochainsMap
/--
info: 'TopComb.cellValue_borelCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellValue_borelCochainsMap

#check @TopComb.filteredPageClass
/--
info: 'TopComb.filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filteredPageClass

#check @TopComb.filteredPageClass_eq
/--
info: 'TopComb.filteredPageClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filteredPageClass_eq

#check @TopComb.surjective_filteredPageClass
/--
info: 'TopComb.surjective_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_filteredPageClass

#check @TopComb.filteredPageClass_eq_zero_iff
/--
info: 'TopComb.filteredPageClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filteredPageClass_eq_zero_iff

#check @TopComb.page_d_filteredPageClass
/--
info: 'TopComb.page_d_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.page_d_filteredPageClass

#check @TopComb.right_app_mem_pairSub
/--
info: 'TopComb.right_app_mem_pairSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.right_app_mem_pairSub

#check @TopComb.right_app_mem_stageSub
/--
info: 'TopComb.right_app_mem_stageSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.right_app_mem_stageSub

#check @TopComb.VanishesOn.comp_stageSub
/--
info: 'TopComb.VanishesOn.comp_stageSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.comp_stageSub

#check @TopComb.filteredPull
/--
info: 'TopComb.filteredPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filteredPull

#check @TopComb.filteredPull_coe
/--
info: 'TopComb.filteredPull_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filteredPull_coe

#check @TopComb.res_cochainComplexMap_eq_zero
/--
info: 'TopComb.res_cochainComplexMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.res_cochainComplexMap_eq_zero

#check @TopComb.skeletalSequenceMap
/--
info: 'TopComb.skeletalSequenceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalSequenceMap

#check @TopComb.skeletalSequenceMap_filteredPageClass
/--
info: 'TopComb.skeletalSequenceMap_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalSequenceMap_filteredPageClass

#check @TopComb.SimplexChart.valueClass_filteredPull
/--
info: 'TopComb.SimplexChart.valueClass_filteredPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_filteredPull

#check @TopComb.moduleCobd_comp
/--
info: 'TopComb.moduleCobd_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleCobd_comp

#check @TopComb.normalizedCocyclesMap
/--
info: 'TopComb.normalizedCocyclesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizedCocyclesMap

#check @TopComb.moduleValues_linearYonedaObjMap
/--
info: 'TopComb.moduleValues_linearYonedaObjMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleValues_linearYonedaObjMap

#check @TopComb.homologyMap_normalizedClass
/--
info: 'TopComb.homologyMap_normalizedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_normalizedClass

#check @TopComb.ChartSystem.valueCocycle
/--
info: 'TopComb.ChartSystem.valueCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueCocycle

#check @TopComb.ChartSystem.exists_moduleSecondPageEquiv
/--
info: 'TopComb.ChartSystem.exists_moduleSecondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_moduleSecondPageEquiv

#check @TopComb.ChartSystem.moduleSecondPageEquiv
/--
info: 'TopComb.ChartSystem.moduleSecondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.moduleSecondPageEquiv

#check @TopComb.ChartSystem.moduleSecondPageEquiv_filteredPageClass
/--
info: 'TopComb.ChartSystem.moduleSecondPageEquiv_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.moduleSecondPageEquiv_filteredPageClass

#check @TopComb.ChartSystem.moduleSecondPageEquiv_naturality
/--
info: 'TopComb.ChartSystem.moduleSecondPageEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.moduleSecondPageEquiv_naturality

#check @TopComb.bilinear_congr
/--
info: 'TopComb.bilinear_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bilinear_congr

#check @TopComb.bilinearDesc
/--
info: 'TopComb.bilinearDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bilinearDesc

#check @TopComb.bilinearDesc_apply
/--
info: 'TopComb.bilinearDesc_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bilinearDesc_apply

#check @TopComb.mem_skeleton_of_vertexCount_le
/--
info: 'TopComb.mem_skeleton_of_vertexCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_skeleton_of_vertexCount_le

#check @TopComb.skeleton_app
/--
info: 'TopComb.skeleton_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeleton_app

#check @TopComb.vertexCount_le_card
/--
info: 'TopComb.vertexCount_le_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCount_le_card

#check @TopComb.yonedaEquiv_symm_mem_skeleton
/--
info: 'TopComb.yonedaEquiv_symm_mem_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.yonedaEquiv_symm_mem_skeleton

#check @TopComb.simplexFront_or_simplexBack_mem_skeleton
/--
info: 'TopComb.simplexFront_or_simplexBack_mem_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFront_or_simplexBack_mem_skeleton

#check @TopComb.PairProduct
/--
info: 'TopComb.PairProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct

#check @TopComb.PairProduct.cochain
/--
info: 'TopComb.PairProduct.cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.cochain

#check @TopComb.PairProduct.cochain_apply
/--
info: 'TopComb.PairProduct.cochain_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.cochain_apply

#check @TopComb.PairProduct.cobd_cochain
/--
info: 'TopComb.PairProduct.cobd_cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.cobd_cochain

#check @TopComb.PairProduct.vanishesOn_cochain
/--
info: 'TopComb.PairProduct.vanishesOn_cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.vanishesOn_cochain

#check @TopComb.PairProduct.cochain_mem_relCocycles
/--
info: 'TopComb.PairProduct.cochain_mem_relCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.cochain_mem_relCocycles

#check @TopComb.PairProduct.isRelCobd_cochain_left
/--
info: 'TopComb.PairProduct.isRelCobd_cochain_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.isRelCobd_cochain_left

#check @TopComb.PairProduct.isRelCobd_cochain_right
/--
info: 'TopComb.PairProduct.isRelCobd_cochain_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.isRelCobd_cochain_right

#check @TopComb.PairProduct.cocycleProduct
/--
info: 'TopComb.PairProduct.cocycleProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.cocycleProduct

#check @TopComb.PairProduct.relProduct
/--
info: 'TopComb.PairProduct.relProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.relProduct

#check @TopComb.PairProduct.relProduct_relClass
/--
info: 'TopComb.PairProduct.relProduct_relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.relProduct_relClass

#check @TopComb.PairProduct.IsOver
/--
info: 'TopComb.PairProduct.IsOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.IsOver

#check @TopComb.PairProduct.vanishesOn_cochain_stageSub
/--
info: 'TopComb.PairProduct.vanishesOn_cochain_stageSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.vanishesOn_cochain_stageSub

#check @TopComb.PairProduct.cochain_mem_filteredCochains
/--
info: 'TopComb.PairProduct.cochain_mem_filteredCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.cochain_mem_filteredCochains

#check @TopComb.PairProduct.filteredProduct
/--
info: 'TopComb.PairProduct.filteredProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.filteredProduct

#check @TopComb.PairProduct.filteredProduct_coe
/--
info: 'TopComb.PairProduct.filteredProduct_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.filteredProduct_coe

#check @TopComb.PairProduct.filteredPageClass_filteredProduct_eq_zero_left
/--
info: 'TopComb.PairProduct.filteredPageClass_filteredProduct_eq_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.filteredPageClass_filteredProduct_eq_zero_left

#check @TopComb.PairProduct.filteredPageClass_filteredProduct_eq_zero_right
/--
info: 'TopComb.PairProduct.filteredPageClass_filteredProduct_eq_zero_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.filteredPageClass_filteredProduct_eq_zero_right

#check @TopComb.PairProduct.pageProduct
/--
info: 'TopComb.PairProduct.pageProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.pageProduct

#check @TopComb.PairProduct.pageProduct_filteredPageClass
/--
info: 'TopComb.PairProduct.pageProduct_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.pageProduct_filteredPageClass

#check @TopComb.PairProduct.page_d_pageProduct
/--
info: 'TopComb.PairProduct.page_d_pageProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.page_d_pageProduct

#check @TopComb.PairProduct.page_d_pageProduct_of_lt_left
/--
info: 'TopComb.PairProduct.page_d_pageProduct_of_lt_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.page_d_pageProduct_of_lt_left

#check @TopComb.PairProduct.page_d_pageProduct_of_lt_right
/--
info: 'TopComb.PairProduct.page_d_pageProduct_of_lt_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.page_d_pageProduct_of_lt_right

#check @TopComb.PairProduct.cochain_assoc
/--
info: 'TopComb.PairProduct.cochain_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.cochain_assoc

#check @TopComb.PairProduct.pageProduct_assoc
/--
info: 'TopComb.PairProduct.pageProduct_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.pageProduct_assoc

#check @TopComb.JoinBorel.mk_smul_eq
/--
info: 'TopComb.JoinBorel.mk_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mk_smul_eq

#check @TopComb.JoinBorel.imageLoop
/--
info: 'TopComb.JoinBorel.imageLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.imageLoop

#check @TopComb.JoinBorel.joined_of_mk_eq
/--
info: 'TopComb.JoinBorel.joined_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.joined_of_mk_eq

#check @TopComb.JoinBorel.mk_eq_of_imageLoop_homotopic
/--
info: 'TopComb.JoinBorel.mk_eq_of_imageLoop_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mk_eq_of_imageLoop_homotopic

#check @TopComb.JoinBorel.imageLoop_homotopic_of_mk_eq
/--
info: 'TopComb.JoinBorel.imageLoop_homotopic_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.imageLoop_homotopic_of_mk_eq

#check @TopComb.JoinBorel.loopComponent
/--
info: 'TopComb.JoinBorel.loopComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.loopComponent

#check @TopComb.JoinBorel.loopComponent_eq
/--
info: 'TopComb.JoinBorel.loopComponent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.loopComponent_eq

#check @TopComb.JoinBorel.fundamentalGroupEquiv
/--
info: 'TopComb.JoinBorel.fundamentalGroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fundamentalGroupEquiv

#check @TopComb.JoinBorel.fundamentalGroupEquiv_imageLoop
/--
info: 'TopComb.JoinBorel.fundamentalGroupEquiv_imageLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fundamentalGroupEquiv_imageLoop

#check @TopComb.JoinBorel.fibreEval_componentSystem_fundamentalGroup
/--
info: 'TopComb.JoinBorel.fibreEval_componentSystem_fundamentalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fibreEval_componentSystem_fundamentalGroup

#check @TopComb.IsNormalizedLocal
/--
info: 'TopComb.IsNormalizedLocal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalizedLocal

#check @TopComb.localCocycles
/--
info: 'TopComb.localCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localCocycles

#check @TopComb.localClass
/--
info: 'TopComb.localClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localClass

#check @TopComb.surjective_localClass
/--
info: 'TopComb.surjective_localClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_localClass

#check @TopComb.localClass_eq_zero_iff
/--
info: 'TopComb.localClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localClass_eq_zero_iff

#check @TopComb.localClass_zero_eq_zero_iff
/--
info: 'TopComb.localClass_zero_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localClass_zero_eq_zero_iff

#check @TopComb.localCocyclesMap
/--
info: 'TopComb.localCocyclesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localCocyclesMap

#check @TopComb.cohomologyCoefficientMap_localClass
/--
info: 'TopComb.cohomologyCoefficientMap_localClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyCoefficientMap_localClass

#check @TopComb.constantCochainIso
/--
info: 'TopComb.constantCochainIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constantCochainIso

#check @TopComb.cochainComplexEval_constantCochainIso
/--
info: 'TopComb.cochainComplexEval_constantCochainIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochainComplexEval_constantCochainIso

#check @TopComb.constantCohomologyEquiv
/--
info: 'TopComb.constantCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constantCohomologyEquiv

#check @TopComb.constantCocycle
/--
info: 'TopComb.constantCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constantCocycle

#check @TopComb.cochainComplexEval_constantCocycle
/--
info: 'TopComb.cochainComplexEval_constantCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochainComplexEval_constantCocycle

#check @TopComb.constantCohomologyEquiv_normalizedClass
/--
info: 'TopComb.constantCohomologyEquiv_normalizedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constantCohomologyEquiv_normalizedClass

#check @TopComb.ChartSystem.LocalValues.IsPairing
/--
info: 'TopComb.ChartSystem.LocalValues.IsPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.IsPairing

#check @TopComb.ChartSystem.LocalValues.equiv_localFace
/--
info: 'TopComb.ChartSystem.LocalValues.equiv_localFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.equiv_localFace

#check @TopComb.ChartSystem.LocalValues.valueCochain_filteredProduct
/--
info: 'TopComb.ChartSystem.LocalValues.valueCochain_filteredProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.valueCochain_filteredProduct

#check @TopComb.ChartSystem.LocalValues.secondPageEquiv_pageProduct
/--
info: 'TopComb.ChartSystem.LocalValues.secondPageEquiv_pageProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.secondPageEquiv_pageProduct

#check @TopComb.ChartSystem.LocalValues.secondPageEquiv_baseAction
/--
info: 'TopComb.ChartSystem.LocalValues.secondPageEquiv_baseAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.secondPageEquiv_baseAction

#check @TopComb.ChartSystem.LocalValues.cohomologyCoefficientMap_secondPageEquiv
/--
info: 'TopComb.ChartSystem.LocalValues.cohomologyCoefficientMap_secondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.cohomologyCoefficientMap_secondPageEquiv

#check @TopComb.ChartSystem.LocalValues
/--
info: 'TopComb.ChartSystem.LocalValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues

#check @TopComb.ChartSystem.LocalValues.valueCochain
/--
info: 'TopComb.ChartSystem.LocalValues.valueCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.valueCochain

#check @TopComb.ChartSystem.LocalValues.equiv_valueCochain
/--
info: 'TopComb.ChartSystem.LocalValues.equiv_valueCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.equiv_valueCochain

#check @TopComb.ChartSystem.LocalValues.isNormalizedLocal_valueCochain
/--
info: 'TopComb.ChartSystem.LocalValues.isNormalizedLocal_valueCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.isNormalizedLocal_valueCochain

#check @TopComb.ChartSystem.LocalValues.d_valueCochain
/--
info: 'TopComb.ChartSystem.LocalValues.d_valueCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.d_valueCochain

#check @TopComb.ChartSystem.LocalValues.valueCocycle
/--
info: 'TopComb.ChartSystem.LocalValues.valueCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.valueCocycle

#check @TopComb.ChartSystem.LocalValues.valueCocycle_coe
/--
info: 'TopComb.ChartSystem.LocalValues.valueCocycle_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.valueCocycle_coe

#check @TopComb.ChartSystem.LocalValues.exists_valueCochain_eq
/--
info: 'TopComb.ChartSystem.LocalValues.exists_valueCochain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.exists_valueCochain_eq

#check @TopComb.ChartSystem.LocalValues.exists_of_valueCochain_eq_zero
/--
info: 'TopComb.ChartSystem.LocalValues.exists_of_valueCochain_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.exists_of_valueCochain_eq_zero

#check @TopComb.ChartSystem.LocalValues.surjective_valueCocycle
/--
info: 'TopComb.ChartSystem.LocalValues.surjective_valueCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.surjective_valueCocycle

#check @TopComb.ChartSystem.LocalValues.valueCochain_eq_of_isRelCobd
/--
info: 'TopComb.ChartSystem.LocalValues.valueCochain_eq_of_isRelCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.valueCochain_eq_of_isRelCobd

#check @TopComb.ChartSystem.LocalValues.exists_isRelCobd_iff_localClass_eq_zero
/--
info: 'TopComb.ChartSystem.LocalValues.exists_isRelCobd_iff_localClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.exists_isRelCobd_iff_localClass_eq_zero

#check @TopComb.ChartSystem.LocalValues.exists_secondPageEquiv
/--
info: 'TopComb.ChartSystem.LocalValues.exists_secondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.exists_secondPageEquiv

#check @TopComb.ChartSystem.LocalValues.secondPageEquiv
/--
info: 'TopComb.ChartSystem.LocalValues.secondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.secondPageEquiv

#check @TopComb.ChartSystem.LocalValues.secondPageEquiv_filteredPageClass
/--
info: 'TopComb.ChartSystem.LocalValues.secondPageEquiv_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.secondPageEquiv_filteredPageClass

#check @TopComb.ChartSystem.LocalValues.secondPageEquiv_naturality
/--
info: 'TopComb.ChartSystem.LocalValues.secondPageEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.LocalValues.secondPageEquiv_naturality

#check @TopComb.bilinearProduct
/--
info: 'TopComb.bilinearProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bilinearProduct

#check @TopComb.moduleCobd_bilinearProduct
/--
info: 'TopComb.moduleCobd_bilinearProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleCobd_bilinearProduct

#check @TopComb.localFace
/--
info: 'TopComb.localFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localFace

#check @TopComb.localFace_apply
/--
info: 'TopComb.localFace_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localFace_apply

#check @TopComb.localFace_eq_zero
/--
info: 'TopComb.localFace_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localFace_eq_zero

#check @TopComb.localFace_id
/--
info: 'TopComb.localFace_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localFace_id

#check @TopComb.localFace_comp
/--
info: 'TopComb.localFace_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localFace_comp

#check @TopComb.localFace_d
/--
info: 'TopComb.localFace_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localFace_d

#check @TopComb.localRestrict
/--
info: 'TopComb.localRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localRestrict

#check @TopComb.localRestrict_d
/--
info: 'TopComb.localRestrict_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localRestrict_d

#check @TopComb.fibrePairing
/--
info: 'TopComb.fibrePairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibrePairing

#check @TopComb.fibrePairing_apply
/--
info: 'TopComb.fibrePairing_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibrePairing_apply

#check @TopComb.map_fibrePairing
/--
info: 'TopComb.map_fibrePairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_fibrePairing

#check @TopComb.localCup
/--
info: 'TopComb.localCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localCup

#check @TopComb.cochainComplexEval_localCup
/--
info: 'TopComb.cochainComplexEval_localCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochainComplexEval_localCup

#check @TopComb.localRestrict_localCup
/--
info: 'TopComb.localRestrict_localCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localRestrict_localCup

#check @TopComb.d_localCup
/--
info: 'TopComb.d_localCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_localCup

#check @TopComb.isNormalizedLocal_localCup
/--
info: 'TopComb.isNormalizedLocal_localCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNormalizedLocal_localCup

#check @TopComb.d_localCup_eq_zero
/--
info: 'TopComb.d_localCup_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_localCup_eq_zero

#check @TopComb.cocycleLocalCup
/--
info: 'TopComb.cocycleLocalCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cocycleLocalCup

#check @TopComb.localCupProduct
/--
info: 'TopComb.localCupProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localCupProduct

#check @TopComb.localCupProduct_kerClass
/--
info: 'TopComb.localCupProduct_kerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localCupProduct_kerClass

#check @TopComb.localCocyclesCup
/--
info: 'TopComb.localCocyclesCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localCocyclesCup

#check @TopComb.localCupProduct_localClass
/--
info: 'TopComb.localCupProduct_localClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localCupProduct_localClass

#check @TopComb.square_paste
/--
info: 'TopComb.square_paste' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.square_paste

#check @TopComb.toE_EMap
/--
info: 'TopComb.toE_EMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toE_EMap

#check @TopComb.toSpectralSequencePageX_naturality
/--
info: 'TopComb.toSpectralSequencePageX_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSpectralSequencePageX_naturality

#check @TopComb.filtrationFunctorArrow_filtrationFunctorMap
/--
info: 'TopComb.filtrationFunctorArrow_filtrationFunctorMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filtrationFunctorArrow_filtrationFunctorMap

#check @TopComb.RepresentsPage.map
/--
info: 'TopComb.RepresentsPage.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentsPage.map

#check @TopComb.RestrictionTower.Represents
/--
info: 'TopComb.RestrictionTower.Represents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.Represents

#check @TopComb.RestrictionTower.toExtend_mem_increasingFiltration
/--
info: 'TopComb.RestrictionTower.toExtend_mem_increasingFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.toExtend_mem_increasingFiltration

#check @TopComb.RestrictionTower.d_toExtend_mem_increasingFiltration
/--
info: 'TopComb.RestrictionTower.d_toExtend_mem_increasingFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.d_toExtend_mem_increasingFiltration

#check @TopComb.RestrictionTower.exists_represents
/--
info: 'TopComb.RestrictionTower.exists_represents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.exists_represents

#check @TopComb.RestrictionTower.Represents.unique
/--
info: 'TopComb.RestrictionTower.Represents.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.Represents.unique

#check @TopComb.RestrictionTower.Represents.add
/--
info: 'TopComb.RestrictionTower.Represents.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.Represents.add

#check @TopComb.RestrictionTower.Represents.smul
/--
info: 'TopComb.RestrictionTower.Represents.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.Represents.smul

#check @TopComb.RestrictionTower.pageClass
/--
info: 'TopComb.RestrictionTower.pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.pageClass

#check @TopComb.RestrictionTower.represents_pageClass
/--
info: 'TopComb.RestrictionTower.represents_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.represents_pageClass

#check @TopComb.RestrictionTower.pageClass_eq_of_represents
/--
info: 'TopComb.RestrictionTower.pageClass_eq_of_represents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.pageClass_eq_of_represents

#check @TopComb.RestrictionTower.surjective_pageClass
/--
info: 'TopComb.RestrictionTower.surjective_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.surjective_pageClass

#check @TopComb.RestrictionTower.pageClass_eq_zero_iff
/--
info: 'TopComb.RestrictionTower.pageClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.pageClass_eq_zero_iff

#check @TopComb.RestrictionTower.page_d_pageClass
/--
info: 'TopComb.RestrictionTower.page_d_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.page_d_pageClass

#check @TopComb.RestrictionTower.factors_increasingFiltration
/--
info: 'TopComb.RestrictionTower.factors_increasingFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.factors_increasingFiltration

#check @TopComb.RestrictionTower.spectralSequenceMap
/--
info: 'TopComb.RestrictionTower.spectralSequenceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.spectralSequenceMap

#check @TopComb.RestrictionTower.map_mem_pageCochains
/--
info: 'TopComb.RestrictionTower.map_mem_pageCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.map_mem_pageCochains

#check @TopComb.RestrictionTower.spectralSequenceMap_pageClass
/--
info: 'TopComb.RestrictionTower.spectralSequenceMap_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.spectralSequenceMap_pageClass

#check @TopComb.RestrictionTower.spectralSequenceMap_id
/--
info: 'TopComb.RestrictionTower.spectralSequenceMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.spectralSequenceMap_id

#check @TopComb.RestrictionTower.spectralSequenceMap_comp
/--
info: 'TopComb.RestrictionTower.spectralSequenceMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.spectralSequenceMap_comp

#check @TopComb.PairProduct.IsMap
/--
info: 'TopComb.PairProduct.IsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.IsMap

#check @TopComb.PairProduct.cochain_comp
/--
info: 'TopComb.PairProduct.cochain_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.cochain_comp

#check @TopComb.PairProduct.relProduct_relPullback
/--
info: 'TopComb.PairProduct.relProduct_relPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.relProduct_relPullback

#check @TopComb.PairProduct.skeletalSequenceMap_pageProduct
/--
info: 'TopComb.PairProduct.skeletalSequenceMap_pageProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.skeletalSequenceMap_pageProduct

#check @TopComb.yonedaEquiv_symm_map_app
/--
info: 'TopComb.yonedaEquiv_symm_map_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.yonedaEquiv_symm_map_app

#check @TopComb.SimplexChart.IsProduct
/--
info: 'TopComb.SimplexChart.IsProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.IsProduct

#check @TopComb.SimplexChart.shuffleValue_pull_cochain
/--
info: 'TopComb.SimplexChart.shuffleValue_pull_cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.shuffleValue_pull_cochain

#check @TopComb.SimplexChart.valueClass_filteredProduct
/--
info: 'TopComb.SimplexChart.valueClass_filteredProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_filteredProduct

#check @TopComb.moduleProduct
/--
info: 'TopComb.moduleProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleProduct

#check @TopComb.isNormalizedValue_moduleProduct
/--
info: 'TopComb.isNormalizedValue_moduleProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNormalizedValue_moduleProduct

#check @TopComb.moduleValues_cupCochain
/--
info: 'TopComb.moduleValues_cupCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleValues_cupCochain

#check @TopComb.exists_moduleProduct_eq
/--
info: 'TopComb.exists_moduleProduct_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_moduleProduct_eq

#check @TopComb.cocycleCup
/--
info: 'TopComb.cocycleCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cocycleCup

#check @TopComb.singularCup_normalizedClass
/--
info: 'TopComb.singularCup_normalizedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCup_normalizedClass

#check @TopComb.PairProduct.coefficientPairing
/--
info: 'TopComb.PairProduct.coefficientPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.coefficientPairing

#check @TopComb.PairProduct.coefficientPairing_tmul
/--
info: 'TopComb.PairProduct.coefficientPairing_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairProduct.coefficientPairing_tmul

#check @TopComb.ChartSystem.IsProduct
/--
info: 'TopComb.ChartSystem.IsProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.IsProduct

#check @TopComb.ChartSystem.valueFunction_filteredProduct
/--
info: 'TopComb.ChartSystem.valueFunction_filteredProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueFunction_filteredProduct

#check @TopComb.ChartSystem.moduleSecondPageEquiv_pageProduct
/--
info: 'TopComb.ChartSystem.moduleSecondPageEquiv_pageProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.moduleSecondPageEquiv_pageProduct

#check @TopComb.shuffleSum
/--
info: 'TopComb.shuffleSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleSum

#check @TopComb.stepLeft
/--
info: 'TopComb.stepLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stepLeft

#check @TopComb.stepRight
/--
info: 'TopComb.stepRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stepRight

#check @TopComb.chainEval_stepLeft
/--
info: 'TopComb.chainEval_stepLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_stepLeft

#check @TopComb.chainEval_stepRight
/--
info: 'TopComb.chainEval_stepRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_stepRight

#check @TopComb.leftSum
/--
info: 'TopComb.leftSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leftSum

#check @TopComb.rightSum
/--
info: 'TopComb.rightSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightSum

#check @TopComb.shuffleSum_succ
/--
info: 'TopComb.shuffleSum_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleSum_succ

#check @TopComb.shuffleSum_eq_of_zero
/--
info: 'TopComb.shuffleSum_eq_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleSum_eq_of_zero

#check @TopComb.shuffleSum_eq_zero
/--
info: 'TopComb.shuffleSum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleSum_eq_zero

#check @TopComb.shuffleSum_congr
/--
info: 'TopComb.shuffleSum_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleSum_congr

#check @TopComb.shuffleSum_smul
/--
info: 'TopComb.shuffleSum_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleSum_smul

#check @TopComb.frontMap
/--
info: 'TopComb.frontMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frontMap

#check @TopComb.backMap
/--
info: 'TopComb.backMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.backMap

#check @TopComb.vertexCount
/--
info: 'TopComb.vertexCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCount

#check @TopComb.vertexCount_le
/--
info: 'TopComb.vertexCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCount_le

#check @TopComb.vertexCount_cone_le
/--
info: 'TopComb.vertexCount_cone_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCount_cone_le

#check @TopComb.vertexCount_cone_of_zero
/--
info: 'TopComb.vertexCount_cone_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCount_cone_of_zero

#check @TopComb.vertexCount_δ_zero
/--
info: 'TopComb.vertexCount_δ_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCount_δ_zero

#check @TopComb.vertexCount_δ_zero_le
/--
info: 'TopComb.vertexCount_δ_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCount_δ_zero_le

#check @TopComb.simplexFront_stepLeft
/--
info: 'TopComb.simplexFront_stepLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFront_stepLeft

#check @TopComb.simplexFront_stepRight
/--
info: 'TopComb.simplexFront_stepRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFront_stepRight

#check @TopComb.simplexBack_cone
/--
info: 'TopComb.simplexBack_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexBack_cone

#check @TopComb.simplexBack_stepLeft
/--
info: 'TopComb.simplexBack_stepLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexBack_stepLeft

#check @TopComb.simplexBack_stepRight
/--
info: 'TopComb.simplexBack_stepRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexBack_stepRight

#check @TopComb.frontMap_cone_δ
/--
info: 'TopComb.frontMap_cone_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frontMap_cone_δ

#check @TopComb.frontMap_cone
/--
info: 'TopComb.frontMap_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frontMap_cone

#check @TopComb.δ_zero_backMap
/--
info: 'TopComb.δ_zero_backMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.δ_zero_backMap

#check @TopComb.prodRestrict
/--
info: 'TopComb.prodRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodRestrict

#check @TopComb.shuffleSum_faceProduct
/--
info: 'TopComb.shuffleSum_faceProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleSum_faceProduct
