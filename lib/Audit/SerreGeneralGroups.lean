module

import TopComb.SerreGeneralGroups.BaseProducts
import TopComb.SerreGeneralGroups.BorelCharts
import TopComb.SerreGeneralGroups.BorelColumn
import TopComb.SerreGeneralGroups.BorelLerayHirsch
import TopComb.SerreGeneralGroups.ChartSystem
import TopComb.SerreGeneralGroups.Convergence
import TopComb.SerreGeneralGroups.CupProducts
import TopComb.SerreGeneralGroups.EvenDegrees
import TopComb.SerreGeneralGroups.FilteredPages
import TopComb.SerreGeneralGroups.Gluing
import TopComb.SerreGeneralGroups.LerayHirsch
import TopComb.SerreGeneralGroups.ModuleCochains
import TopComb.SerreGeneralGroups.NormalizedCochains
import TopComb.SerreGeneralGroups.ProductSimplices
import TopComb.SerreGeneralGroups.SecondPage
import TopComb.SerreGeneralGroups.SimplexCharts
import TopComb.SerreGeneralGroups.SimplexCochains
import TopComb.SerreGeneralGroups.SimplexLifts
import TopComb.SerreGeneralGroups.SingularCharts
import TopComb.SerreGeneralGroups.SubcomplexTower
import TopComb.SerreGeneralGroups.TensorForm

#check @TopComb.simplexFront
/--
info: 'TopComb.simplexFront' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFront

#check @TopComb.simplexBack
/--
info: 'TopComb.simplexBack' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexBack

#check @TopComb.simplexFront_app
/--
info: 'TopComb.simplexFront_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFront_app

#check @TopComb.map_map_eq
/--
info: 'TopComb.map_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_map_eq

#check @TopComb.map_map_eq_map
/--
info: 'TopComb.map_map_eq_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_map_eq_map

#check @TopComb.faceProduct
/--
info: 'TopComb.faceProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceProduct

#check @TopComb.simplexCobd_faceProduct
/--
info: 'TopComb.simplexCobd_faceProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd_faceProduct

#check @TopComb.baseProduct
/--
info: 'TopComb.baseProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProduct

#check @TopComb.baseProduct_apply
/--
info: 'TopComb.baseProduct_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProduct_apply

#check @TopComb.baseProduct_add_left
/--
info: 'TopComb.baseProduct_add_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProduct_add_left

#check @TopComb.baseProduct_smul_left
/--
info: 'TopComb.baseProduct_smul_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProduct_smul_left

#check @TopComb.baseProduct_zero_left
/--
info: 'TopComb.baseProduct_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProduct_zero_left

#check @TopComb.simplexCobd_baseProduct
/--
info: 'TopComb.simplexCobd_baseProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd_baseProduct

#check @TopComb.simplexCobd_baseProduct_cocycle
/--
info: 'TopComb.simplexCobd_baseProduct_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd_baseProduct_cocycle

#check @TopComb.IsNormalizedCochain
/--
info: 'TopComb.IsNormalizedCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalizedCochain

#check @TopComb.degenerate_of_mem_skeleton
/--
info: 'TopComb.degenerate_of_mem_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degenerate_of_mem_skeleton

#check @TopComb.vanishesOn_baseProduct
/--
info: 'TopComb.vanishesOn_baseProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishesOn_baseProduct

#check @TopComb.baseProduct_mem_relCocycles
/--
info: 'TopComb.baseProduct_mem_relCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProduct_mem_relCocycles

#check @TopComb.baseProduct_mem_filteredCochains
/--
info: 'TopComb.baseProduct_mem_filteredCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProduct_mem_filteredCochains

#check @TopComb.productElt
/--
info: 'TopComb.productElt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productElt

#check @TopComb.isFullFront_iff
/--
info: 'TopComb.isFullFront_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFullFront_iff

#check @TopComb.map_mem_degenerate
/--
info: 'TopComb.map_mem_degenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_mem_degenerate

#check @TopComb.ChartSystem.lastVertex
/--
info: 'TopComb.ChartSystem.lastVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.lastVertex

#check @TopComb.ChartSystem.pull_baseProduct
/--
info: 'TopComb.ChartSystem.pull_baseProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.pull_baseProduct

#check @TopComb.ChartSystem.valueClass_baseProduct
/--
info: 'TopComb.ChartSystem.valueClass_baseProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_baseProduct

#check @TopComb.JoinBorel.singularPair
/--
info: 'TopComb.JoinBorel.singularPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularPair

#check @TopComb.JoinBorel.singularFibre
/--
info: 'TopComb.JoinBorel.singularFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularFibre

#check @TopComb.JoinBorel.singularProj
/--
info: 'TopComb.JoinBorel.singularProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularProj

#check @TopComb.JoinBorel.singularSmul
/--
info: 'TopComb.JoinBorel.singularSmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularSmul

#check @TopComb.JoinBorel.singularQuotient
/--
info: 'TopComb.JoinBorel.singularQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularQuotient

#check @TopComb.JoinBorel.borelMap
/--
info: 'TopComb.JoinBorel.borelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.borelMap

#check @TopComb.JoinBorel.borelMap_mem
/--
info: 'TopComb.JoinBorel.borelMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.borelMap_mem

#check @TopComb.JoinBorel.singularSimplex_borelMap
/--
info: 'TopComb.JoinBorel.singularSimplex_borelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularSimplex_borelMap

#check @TopComb.JoinBorel.borelChart
/--
info: 'TopComb.JoinBorel.borelChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.borelChart

#check @TopComb.JoinBorel.eq_of_mk_eq
/--
info: 'TopComb.JoinBorel.eq_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.eq_of_mk_eq

#check @TopComb.JoinBorel.exists_continuous_mk_eq
/--
info: 'TopComb.JoinBorel.exists_continuous_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_continuous_mk_eq

#check @TopComb.JoinBorel.isPullback_borelChart
/--
info: 'TopComb.JoinBorel.isPullback_borelChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isPullback_borelChart

#check @TopComb.JoinBorel.exists_valueClass_borelChart_eq
/--
info: 'TopComb.JoinBorel.exists_valueClass_borelChart_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_valueClass_borelChart_eq

#check @TopComb.JoinBorel.pointSimplex
/--
info: 'TopComb.JoinBorel.pointSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pointSimplex

#check @TopComb.JoinBorel.exists_eq_pointSimplex
/--
info: 'TopComb.JoinBorel.exists_eq_pointSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_eq_pointSimplex

#check @TopComb.JoinBorel.chartSystem
/--
info: 'TopComb.JoinBorel.chartSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.chartSystem

#check @TopComb.JoinBorel.isFibre_fiberAt
/--
info: 'TopComb.JoinBorel.isFibre_fiberAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isFibre_fiberAt

#check @TopComb.JoinBorel.singularCohomologyMap_smulPairMap_eq_of_joined
/--
info: 'TopComb.JoinBorel.singularCohomologyMap_smulPairMap_eq_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularCohomologyMap_smulPairMap_eq_of_joined

#check @TopComb.JoinBorel.componentRepresentation
/--
info: 'TopComb.JoinBorel.componentRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentRepresentation

#check @TopComb.JoinBorel.componentRepresentation_mk
/--
info: 'TopComb.JoinBorel.componentRepresentation_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentRepresentation_mk

#check @TopComb.JoinBorel.mem_invariants_componentRepresentation
/--
info: 'TopComb.JoinBorel.mem_invariants_componentRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mem_invariants_componentRepresentation

#check @TopComb.JoinBorel.invariants_singularSmul
/--
info: 'TopComb.JoinBorel.invariants_singularSmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.invariants_singularSmul

#check @TopComb.JoinBorel.serreTower
/--
info: 'TopComb.JoinBorel.serreTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.serreTower

#check @TopComb.JoinBorel.d_fiberAt_eq_zero
/--
info: 'TopComb.JoinBorel.d_fiberAt_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.d_fiberAt_eq_zero

#check @TopComb.JoinBorel.exists_secondPageEquiv_serreTower
/--
info: 'TopComb.JoinBorel.exists_secondPageEquiv_serreTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_secondPageEquiv_serreTower

#check @TopComb.JoinBorel.singularCohomologyMap_fiberAt_eq'
/--
info: 'TopComb.JoinBorel.singularCohomologyMap_fiberAt_eq'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularCohomologyMap_fiberAt_eq'

#check @TopComb.JoinBorel.singularCohomologyMap_smulPairMap_fiberAt
/--
info: 'TopComb.JoinBorel.singularCohomologyMap_smulPairMap_fiberAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularCohomologyMap_smulPairMap_fiberAt

#check @TopComb.JoinBorel.exists_extension_of_columnDegenerates
/--
info: 'TopComb.JoinBorel.exists_extension_of_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_extension_of_columnDegenerates

#check @TopComb.JoinBorel.surjective_fiberAt_iff_columnDegenerates
/--
info: 'TopComb.JoinBorel.surjective_fiberAt_iff_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.surjective_fiberAt_iff_columnDegenerates

#check @TopComb.ChartSystem.bijective_pairLerayHirsch
/--
info: 'TopComb.ChartSystem.bijective_pairLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.bijective_pairLerayHirsch

#check @TopComb.JoinBorel.degenerates_serreTower
/--
info: 'TopComb.JoinBorel.degenerates_serreTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.degenerates_serreTower

#check @TopComb.JoinBorel.exists_basis_fiberAt
/--
info: 'TopComb.JoinBorel.exists_basis_fiberAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_basis_fiberAt

#check @TopComb.JoinBorel.surjective_fiberAt_iff_degenerates
/--
info: 'TopComb.JoinBorel.surjective_fiberAt_iff_degenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.surjective_fiberAt_iff_degenerates

#check @TopComb.JoinBorel.exists_basis_of_surjective_fiberAt
/--
info: 'TopComb.JoinBorel.exists_basis_of_surjective_fiberAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_basis_of_surjective_fiberAt

#check @TopComb.SimplexChart.copy
/--
info: 'TopComb.SimplexChart.copy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.copy

#check @TopComb.SimplexChart.IsPullback.copy
/--
info: 'TopComb.SimplexChart.IsPullback.copy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.IsPullback.copy

#check @TopComb.SimplexChart.valueClass_congr
/--
info: 'TopComb.SimplexChart.valueClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_congr

#check @TopComb.SimplexChart.valueClass_zero
/--
info: 'TopComb.SimplexChart.valueClass_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_zero

#check @TopComb.SimplexChart.valueClass_eq_zero_of_isRelCobd
/--
info: 'TopComb.SimplexChart.valueClass_eq_zero_of_isRelCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_eq_zero_of_isRelCobd

#check @TopComb.SimplexChart.valueClass_eq_of_isRelCobd
/--
info: 'TopComb.SimplexChart.valueClass_eq_of_isRelCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_eq_of_isRelCobd

#check @TopComb.relPullback
/--
info: 'TopComb.relPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relPullback

#check @TopComb.ChartSystem
/--
info: 'TopComb.ChartSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem

#check @TopComb.ChartSystem.lift
/--
info: 'TopComb.ChartSystem.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.lift

#check @TopComb.ChartSystem.proj_lift
/--
info: 'TopComb.ChartSystem.proj_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.proj_lift

#check @TopComb.ChartSystem.trivialSystem
/--
info: 'TopComb.ChartSystem.trivialSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.trivialSystem

#check @TopComb.ChartSystem.trivialSystem_valueClass
/--
info: 'TopComb.ChartSystem.trivialSystem_valueClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.trivialSystem_valueClass

#check @TopComb.ChartSystem.valueClass_face
/--
info: 'TopComb.ChartSystem.valueClass_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_face

#check @TopComb.ChartSystem.valueClass_cobd
/--
info: 'TopComb.ChartSystem.valueClass_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_cobd

#check @TopComb.ChartSystem.valueClass_translate
/--
info: 'TopComb.ChartSystem.valueClass_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_translate

#check @TopComb.ChartSystem.invariants
/--
info: 'TopComb.ChartSystem.invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.invariants

#check @TopComb.ChartSystem.mem_invariants
/--
info: 'TopComb.ChartSystem.mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.mem_invariants

#check @TopComb.ChartSystem.sum_valueClass_eq_zero
/--
info: 'TopComb.ChartSystem.sum_valueClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.sum_valueClass_eq_zero

#check @TopComb.ChartSystem.valueClass_eq_of_mem_two
/--
info: 'TopComb.ChartSystem.valueClass_eq_of_mem_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_eq_of_mem_two

#check @TopComb.ChartSystem.valueClass_mem_invariants
/--
info: 'TopComb.ChartSystem.valueClass_mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_mem_invariants

#check @TopComb.ChartSystem.valueClass_eq_of_invariant
/--
info: 'TopComb.ChartSystem.valueClass_eq_of_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_eq_of_invariant

#check @TopComb.ChartSystem.exists_mem_filteredCochains_two
/--
info: 'TopComb.ChartSystem.exists_mem_filteredCochains_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_mem_filteredCochains_two

#check @TopComb.ChartSystem.IsFibre
/--
info: 'TopComb.ChartSystem.IsFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.IsFibre

#check @TopComb.ChartSystem.valueClass_cocycle
/--
info: 'TopComb.ChartSystem.valueClass_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_cocycle

#check @TopComb.ChartSystem.relPullback_mem_invariants
/--
info: 'TopComb.ChartSystem.relPullback_mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.relPullback_mem_invariants

#check @TopComb.ChartSystem.exists_of_columnDegenerates
/--
info: 'TopComb.ChartSystem.exists_of_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_of_columnDegenerates

#check @TopComb.ChartSystem.columnDegenerates_zero_of_surjective
/--
info: 'TopComb.ChartSystem.columnDegenerates_zero_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.columnDegenerates_zero_of_surjective

#check @TopComb.ChartSystem.surjective_iff
/--
info: 'TopComb.ChartSystem.surjective_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.surjective_iff

#check @TopComb.ChartSystem.exists_secondPageEquiv
/--
info: 'TopComb.ChartSystem.exists_secondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_secondPageEquiv

#check @TopComb.skeletalFiltration
/--
info: 'TopComb.skeletalFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalFiltration

#check @TopComb.mem_skeletalFiltration
/--
info: 'TopComb.mem_skeletalFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_skeletalFiltration

#check @TopComb.skeletalFiltration_anti
/--
info: 'TopComb.skeletalFiltration_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalFiltration_anti

#check @TopComb.skeletalFiltration_zero
/--
info: 'TopComb.skeletalFiltration_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalFiltration_zero

#check @TopComb.skeletalFiltration_eq_bot
/--
info: 'TopComb.skeletalFiltration_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalFiltration_eq_bot

#check @TopComb.exists_pageEquiv_filtrationQuotient
/--
info: 'TopComb.exists_pageEquiv_filtrationQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pageEquiv_filtrationQuotient

#check @TopComb.IsClassOfValues
/--
info: 'TopComb.IsClassOfValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClassOfValues

#check @TopComb.values_singularCochain_d
/--
info: 'TopComb.values_singularCochain_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.values_singularCochain_d

#check @TopComb.exists_isClassOfValues
/--
info: 'TopComb.exists_isClassOfValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClassOfValues

#check @TopComb.IsClassOfValues.eq_zero
/--
info: 'TopComb.IsClassOfValues.eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClassOfValues.eq_zero

#check @TopComb.IsClassOfValues.isRelCobd
/--
info: 'TopComb.IsClassOfValues.isRelCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClassOfValues.isRelCobd

#check @TopComb.IsClassOfValues.sub
/--
info: 'TopComb.IsClassOfValues.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClassOfValues.sub

#check @TopComb.exists_values_of_class
/--
info: 'TopComb.exists_values_of_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_values_of_class

#check @TopComb.relValues_eq_cochainValuesEquiv
/--
info: 'TopComb.relValues_eq_cochainValuesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_eq_cochainValuesEquiv

#check @TopComb.homologyπ_eq_kerClass
/--
info: 'TopComb.homologyπ_eq_kerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyπ_eq_kerClass

#check @TopComb.relValues_cupCochain
/--
info: 'TopComb.relValues_cupCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_cupCochain

#check @TopComb.pullbackCup_relClass
/--
info: 'TopComb.pullbackCup_relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackCup_relClass

#check @TopComb.ChartSystem.exists_isRelCobd_of_subsingleton
/--
info: 'TopComb.ChartSystem.exists_isRelCobd_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_isRelCobd_of_subsingleton

#check @TopComb.ChartSystem.exists_isRelCobd_of_base
/--
info: 'TopComb.ChartSystem.exists_isRelCobd_of_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_isRelCobd_of_base

#check @TopComb.ChartSystem.degenerates_of_even
/--
info: 'TopComb.ChartSystem.degenerates_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.degenerates_of_even

#check @TopComb.JoinBorel.singularCohomologyMap_smulPairMap_of_pathConnected
/--
info: 'TopComb.JoinBorel.singularCohomologyMap_smulPairMap_of_pathConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularCohomologyMap_smulPairMap_of_pathConnected

#check @TopComb.JoinBorel.degenerates_serreTower_of_even
/--
info: 'TopComb.JoinBorel.degenerates_serreTower_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.degenerates_serreTower_of_even

#check @TopComb.JoinBorel.surjective_fiberAt_of_even
/--
info: 'TopComb.JoinBorel.surjective_fiberAt_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.surjective_fiberAt_of_even

#check @TopComb.JoinBorel.exists_basis_of_even
/--
info: 'TopComb.JoinBorel.exists_basis_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_basis_of_even

#check @TopComb.vanishesOn_pairSub
/--
info: 'TopComb.vanishesOn_pairSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishesOn_pairSub

#check @TopComb.vanishesOn_stageSub_zero
/--
info: 'TopComb.vanishesOn_stageSub_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishesOn_stageSub_zero

#check @TopComb.relCocycles_le_filteredCochains
/--
info: 'TopComb.relCocycles_le_filteredCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relCocycles_le_filteredCochains

#check @TopComb.toOne
/--
info: 'TopComb.toOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toOne

#check @TopComb.pageCochainsEquiv
/--
info: 'TopComb.pageCochainsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pageCochainsEquiv

#check @TopComb.pageCochainsEquiv_coe
/--
info: 'TopComb.pageCochainsEquiv_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pageCochainsEquiv_coe

#check @TopComb.exists_res_iff_isRelCobd
/--
info: 'TopComb.exists_res_iff_isRelCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_res_iff_isRelCobd

#check @TopComb.exists_filteredPageHom
/--
info: 'TopComb.exists_filteredPageHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_filteredPageHom

#check @TopComb.columnDegenerates_iff_filteredCochains
/--
info: 'TopComb.columnDegenerates_iff_filteredCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.columnDegenerates_iff_filteredCochains

#check @TopComb.columnDegenerates_of_neg
/--
info: 'TopComb.columnDegenerates_of_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.columnDegenerates_of_neg

#check @TopComb.degenerates_iff_columnDegenerates
/--
info: 'TopComb.degenerates_iff_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degenerates_iff_columnDegenerates

#check @TopComb.SimplexChart.IsPullback
/--
info: 'TopComb.SimplexChart.IsPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.IsPullback

#check @TopComb.TrivialSystem
/--
info: 'TopComb.TrivialSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialSystem

#check @TopComb.TrivialSystem.unique_chart
/--
info: 'TopComb.TrivialSystem.unique_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialSystem.unique_chart

#check @TopComb.TrivialSystem.over_notMem_skeleton
/--
info: 'TopComb.TrivialSystem.over_notMem_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialSystem.over_notMem_skeleton

#check @TopComb.TrivialSystem.exists_glue
/--
info: 'TopComb.TrivialSystem.exists_glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialSystem.exists_glue

#check @TopComb.TrivialSystem.vanishesOn_succ
/--
info: 'TopComb.TrivialSystem.vanishesOn_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialSystem.vanishesOn_succ

#check @TopComb.TrivialSystem.exists_valueClass_eq
/--
info: 'TopComb.TrivialSystem.exists_valueClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialSystem.exists_valueClass_eq

#check @TopComb.TrivialSystem.exists_of_valueClass_eq_zero
/--
info: 'TopComb.TrivialSystem.exists_of_valueClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrivialSystem.exists_of_valueClass_eq_zero

#check @TopComb.IsRelCobd.simplexCobd_eq_zero
/--
info: 'TopComb.IsRelCobd.simplexCobd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.simplexCobd_eq_zero

#check @TopComb.IsRelCobd.mono
/--
info: 'TopComb.IsRelCobd.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.mono

#check @TopComb.pairSub_le_stageSub
/--
info: 'TopComb.pairSub_le_stageSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSub_le_stageSub

#check @TopComb.ChartSystem.coordinate
/--
info: 'TopComb.ChartSystem.coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.coordinate

#check @TopComb.ChartSystem.isNormalizedCochain_coordinate
/--
info: 'TopComb.ChartSystem.isNormalizedCochain_coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.isNormalizedCochain_coordinate

#check @TopComb.ChartSystem.repr_valueClass
/--
info: 'TopComb.ChartSystem.repr_valueClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.repr_valueClass

#check @TopComb.ChartSystem.simplexCobd_coordinate
/--
info: 'TopComb.ChartSystem.simplexCobd_coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.simplexCobd_coordinate

#check @TopComb.ChartSystem.simplexCobd_coordinate_eq_zero
/--
info: 'TopComb.ChartSystem.simplexCobd_coordinate_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.simplexCobd_coordinate_eq_zero

#check @TopComb.ChartSystem.invariants_eq_top_of_basis
/--
info: 'TopComb.ChartSystem.invariants_eq_top_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.invariants_eq_top_of_basis

#check @TopComb.ChartSystem.valueClass_sum_productElt
/--
info: 'TopComb.ChartSystem.valueClass_sum_productElt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueClass_sum_productElt

#check @TopComb.ChartSystem.exists_sub_sum_baseProduct
/--
info: 'TopComb.ChartSystem.exists_sub_sum_baseProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_sub_sum_baseProduct

#check @TopComb.ChartSystem.exists_eq_sum_baseProduct
/--
info: 'TopComb.ChartSystem.exists_eq_sum_baseProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_eq_sum_baseProduct

#check @TopComb.ChartSystem.simplexCobd_sum_baseProduct_eq_zero
/--
info: 'TopComb.ChartSystem.simplexCobd_sum_baseProduct_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.simplexCobd_sum_baseProduct_eq_zero

#check @TopComb.ChartSystem.exists_simplexCobd_sub_eq_zero
/--
info: 'TopComb.ChartSystem.exists_simplexCobd_sub_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_simplexCobd_sub_eq_zero

#check @TopComb.ChartSystem.degenerates_of_basis
/--
info: 'TopComb.ChartSystem.degenerates_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.degenerates_of_basis

#check @TopComb.ChartSystem.mem_of_baseProduct_mem
/--
info: 'TopComb.ChartSystem.mem_of_baseProduct_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.mem_of_baseProduct_mem

#check @TopComb.ChartSystem.isRelCobd_stageSub
/--
info: 'TopComb.ChartSystem.isRelCobd_stageSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.isRelCobd_stageSub

#check @TopComb.productSum
/--
info: 'TopComb.productSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productSum

#check @TopComb.ChartSystem.productSum_eq_add
/--
info: 'TopComb.ChartSystem.productSum_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.productSum_eq_add

#check @TopComb.ChartSystem.isRelCobd_of_productSum
/--
info: 'TopComb.ChartSystem.isRelCobd_of_productSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.isRelCobd_of_productSum

#check @TopComb.moduleCochains
/--
info: 'TopComb.moduleCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleCochains

#check @TopComb.moduleCobd
/--
info: 'TopComb.moduleCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleCobd

#check @TopComb.moduleCobd_apply
/--
info: 'TopComb.moduleCobd_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleCobd_apply

#check @TopComb.moduleValues
/--
info: 'TopComb.moduleValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleValues

#check @TopComb.moduleValues_eq
/--
info: 'TopComb.moduleValues_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleValues_eq

#check @TopComb.moduleValues_d
/--
info: 'TopComb.moduleValues_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleValues_d

#check @TopComb.IsNormalizedValue
/--
info: 'TopComb.IsNormalizedValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalizedValue

#check @TopComb.normalizeModuleCochain
/--
info: 'TopComb.normalizeModuleCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizeModuleCochain

#check @TopComb.isNormalizedValue_normalize
/--
info: 'TopComb.isNormalizedValue_normalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNormalizedValue_normalize

#check @TopComb.normalizeModuleCochain_eq
/--
info: 'TopComb.normalizeModuleCochain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizeModuleCochain_eq

#check @TopComb.d_normalizeModuleCochain
/--
info: 'TopComb.d_normalizeModuleCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_normalizeModuleCochain

#check @TopComb.exists_d_eq_normalize_sub
/--
info: 'TopComb.exists_d_eq_normalize_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_d_eq_normalize_sub

#check @TopComb.normalizedCocycles
/--
info: 'TopComb.normalizedCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizedCocycles

#check @TopComb.d_moduleValues_symm
/--
info: 'TopComb.d_moduleValues_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_moduleValues_symm

#check @TopComb.normalizedClass
/--
info: 'TopComb.normalizedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizedClass

#check @TopComb.surjective_normalizedClass
/--
info: 'TopComb.surjective_normalizedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_normalizedClass

#check @TopComb.normalizedClass_eq_zero_iff
/--
info: 'TopComb.normalizedClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizedClass_eq_zero_iff

#check @TopComb.normalizedClass_zero_eq_zero_iff
/--
info: 'TopComb.normalizedClass_zero_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizedClass_zero_eq_zero_iff

#check @TopComb.normalizationMap
/--
info: 'TopComb.normalizationMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizationMap

#check @TopComb.normalizeCochain
/--
info: 'TopComb.normalizeCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizeCochain

#check @TopComb.isNormalizedCochain_normalizeCochain
/--
info: 'TopComb.isNormalizedCochain_normalizeCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNormalizedCochain_normalizeCochain

#check @TopComb.normalizeCochain_cobd
/--
info: 'TopComb.normalizeCochain_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizeCochain_cobd

#check @TopComb.normalizeCochain_eq
/--
info: 'TopComb.normalizeCochain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizeCochain_eq

#check @TopComb.exists_isNormalizedCochain
/--
info: 'TopComb.exists_isNormalizedCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isNormalizedCochain

#check @TopComb.exists_isNormalizedCochain_cobd
/--
info: 'TopComb.exists_isNormalizedCochain_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isNormalizedCochain_cobd

#check @TopComb.shuffleValue
/--
info: 'TopComb.shuffleValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleValue

#check @TopComb.shuffleValue_apply
/--
info: 'TopComb.shuffleValue_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleValue_apply

#check @TopComb.shuffleValue_comp
/--
info: 'TopComb.shuffleValue_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleValue_comp

#check @TopComb.faceRestrict
/--
info: 'TopComb.faceRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceRestrict

#check @TopComb.shuffleValue_zero_left
/--
info: 'TopComb.shuffleValue_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleValue_zero_left

#check @TopComb.chainEval_sum_faces
/--
info: 'TopComb.chainEval_sum_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_sum_faces

#check @TopComb.shuffleValue_cobd
/--
info: 'TopComb.shuffleValue_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleValue_cobd

#check @TopComb.shuffleValue_cobd_zero
/--
info: 'TopComb.shuffleValue_cobd_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleValue_cobd_zero

#check @TopComb.shuffleValue_cobd_left
/--
info: 'TopComb.shuffleValue_cobd_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleValue_cobd_left

#check @TopComb.boxSub
/--
info: 'TopComb.boxSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boxSub

#check @TopComb.hornSub
/--
info: 'TopComb.hornSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hornSub

#check @TopComb.mem_boxSub
/--
info: 'TopComb.mem_boxSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_boxSub

#check @TopComb.mem_hornSub
/--
info: 'TopComb.mem_hornSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_hornSub

#check @TopComb.face_mem_boundary
/--
info: 'TopComb.face_mem_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.face_mem_boundary

#check @TopComb.face_mem_horn
/--
info: 'TopComb.face_mem_horn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.face_mem_horn

#check @TopComb.face_zero_mem_horn_iff
/--
info: 'TopComb.face_zero_mem_horn_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.face_zero_mem_horn_iff

#check @TopComb.face_zero_injective
/--
info: 'TopComb.face_zero_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.face_zero_injective

#check @TopComb.mem_horn_or_exists_face
/--
info: 'TopComb.mem_horn_or_exists_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_horn_or_exists_face

#check @TopComb.VanishesOn.faceRestrict_box
/--
info: 'TopComb.VanishesOn.faceRestrict_box' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.faceRestrict_box

#check @TopComb.VanishesOn.faceRestrict_horn
/--
info: 'TopComb.VanishesOn.faceRestrict_horn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.faceRestrict_horn

#check @TopComb.VanishesOn.faceRestrict_zero
/--
info: 'TopComb.VanishesOn.faceRestrict_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.faceRestrict_zero

#check @TopComb.simplexCobd_faceRestrict
/--
info: 'TopComb.simplexCobd_faceRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd_faceRestrict

#check @TopComb.faceExtend
/--
info: 'TopComb.faceExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceExtend

#check @TopComb.faceRestrict_faceExtend
/--
info: 'TopComb.faceRestrict_faceExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceRestrict_faceExtend

#check @TopComb.vanishesOn_faceExtend
/--
info: 'TopComb.vanishesOn_faceExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishesOn_faceExtend

#check @TopComb.vanishesOn_box_of_horn
/--
info: 'TopComb.vanishesOn_box_of_horn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishesOn_box_of_horn

#check @TopComb.vertexContraction
/--
info: 'TopComb.vertexContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexContraction

#check @TopComb.productContraction
/--
info: 'TopComb.productContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productContraction

#check @TopComb.productContraction_mem_horn
/--
info: 'TopComb.productContraction_mem_horn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productContraction_mem_horn

#check @TopComb.isRelCobd_horn
/--
info: 'TopComb.isRelCobd_horn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRelCobd_horn

#check @TopComb.hornSub_le_boxSub
/--
info: 'TopComb.hornSub_le_boxSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hornSub_le_boxSub

#check @TopComb.VanishesOn.shuffleValue
/--
info: 'TopComb.VanishesOn.shuffleValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.shuffleValue

#check @TopComb.VanishesOn.of_box
/--
info: 'TopComb.VanishesOn.of_box' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.of_box

#check @TopComb.VanishesOn.of_horn
/--
info: 'TopComb.VanishesOn.of_horn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.of_horn

#check @TopComb.isRelCobd_shuffleValue_cobd
/--
info: 'TopComb.isRelCobd_shuffleValue_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRelCobd_shuffleValue_cobd

#check @TopComb.boxSub_zero_le
/--
info: 'TopComb.boxSub_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boxSub_zero_le

#check @TopComb.isRelCobd_of_shuffleValue
/--
info: 'TopComb.isRelCobd_of_shuffleValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRelCobd_of_shuffleValue

#check @TopComb.exists_shuffleValue
/--
info: 'TopComb.exists_shuffleValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_shuffleValue

#check @TopComb.IsFullFront
/--
info: 'TopComb.IsFullFront' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFullFront

#check @TopComb.backCochain
/--
info: 'TopComb.backCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.backCochain

#check @TopComb.backCochain_of_isFullFront
/--
info: 'TopComb.backCochain_of_isFullFront' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.backCochain_of_isFullFront

#check @TopComb.backCochain_of_not
/--
info: 'TopComb.backCochain_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.backCochain_of_not

#check @TopComb.chainEval_prodConeChain
/--
info: 'TopComb.chainEval_prodConeChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_prodConeChain

#check @TopComb.chainEval_shuffleChain_eq_zero
/--
info: 'TopComb.chainEval_shuffleChain_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_shuffleChain_eq_zero

#check @TopComb.isFullFront_cone_iff
/--
info: 'TopComb.isFullFront_cone_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFullFront_cone_iff

#check @TopComb.chainEval_backCochain
/--
info: 'TopComb.chainEval_backCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_backCochain

#check @TopComb.shuffleValue_backCochain
/--
info: 'TopComb.shuffleValue_backCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shuffleValue_backCochain

#check @TopComb.ChartSystem.valueFunction
/--
info: 'TopComb.ChartSystem.valueFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueFunction

#check @TopComb.ChartSystem.isNormalizedValue_valueFunction
/--
info: 'TopComb.ChartSystem.isNormalizedValue_valueFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.isNormalizedValue_valueFunction

#check @TopComb.ChartSystem.valueFunction_proj
/--
info: 'TopComb.ChartSystem.valueFunction_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueFunction_proj

#check @TopComb.ChartSystem.moduleCobd_valueFunction
/--
info: 'TopComb.ChartSystem.moduleCobd_valueFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.moduleCobd_valueFunction

#check @TopComb.ChartSystem.valueFunction_mem_normalizedCocycles
/--
info: 'TopComb.ChartSystem.valueFunction_mem_normalizedCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueFunction_mem_normalizedCocycles

#check @TopComb.ChartSystem.exists_valueFunction_eq
/--
info: 'TopComb.ChartSystem.exists_valueFunction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_valueFunction_eq

#check @TopComb.ChartSystem.exists_of_valueFunction_eq_zero
/--
info: 'TopComb.ChartSystem.exists_of_valueFunction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_of_valueFunction_eq_zero

#check @TopComb.ChartSystem.exists_valueFunction_eq_of_cocycle
/--
info: 'TopComb.ChartSystem.exists_valueFunction_eq_of_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_valueFunction_eq_of_cocycle

#check @TopComb.ChartSystem.valueFunction_eq_of_isRelCobd
/--
info: 'TopComb.ChartSystem.valueFunction_eq_of_isRelCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.valueFunction_eq_of_isRelCobd

#check @TopComb.ChartSystem.exists_isRelCobd_iff_normalizedClass_eq_zero
/--
info: 'TopComb.ChartSystem.exists_isRelCobd_iff_normalizedClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_isRelCobd_iff_normalizedClass_eq_zero

#check @TopComb.ChartSystem.exists_secondPageEquiv_module
/--
info: 'TopComb.ChartSystem.exists_secondPageEquiv_module' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_secondPageEquiv_module

#check @TopComb.JoinBorel.nonempty_secondPageEquiv_serreTower
/--
info: 'TopComb.JoinBorel.nonempty_secondPageEquiv_serreTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.nonempty_secondPageEquiv_serreTower

#check @TopComb.JoinBorel.nonempty_secondPageEquiv_of_pathConnected
/--
info: 'TopComb.JoinBorel.nonempty_secondPageEquiv_of_pathConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.nonempty_secondPageEquiv_of_pathConnected

#check @TopComb.stageSub
/--
info: 'TopComb.stageSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stageSub

#check @TopComb.mem_stageSub
/--
info: 'TopComb.mem_stageSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_stageSub

#check @TopComb.stageSub_mono
/--
info: 'TopComb.stageSub_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stageSub_mono

#check @TopComb.mem_of_map_epi
/--
info: 'TopComb.mem_of_map_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_map_epi

#check @TopComb.yonedaEquiv_symm_app_eq
/--
info: 'TopComb.yonedaEquiv_symm_app_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.yonedaEquiv_symm_app_eq

#check @TopComb.epi_of_notMem_boundary
/--
info: 'TopComb.epi_of_notMem_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.epi_of_notMem_boundary

#check @TopComb.notMem_boundary_of_epi
/--
info: 'TopComb.notMem_boundary_of_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_boundary_of_epi

#check @TopComb.mem_skeleton_of_mem_boundary
/--
info: 'TopComb.mem_skeleton_of_mem_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_skeleton_of_mem_boundary

#check @TopComb.notMem_skeleton_of_epi
/--
info: 'TopComb.notMem_skeleton_of_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_skeleton_of_epi

#check @TopComb.exists_nonDegenerate_of_mem_skeleton
/--
info: 'TopComb.exists_nonDegenerate_of_mem_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nonDegenerate_of_mem_skeleton

#check @TopComb.mem_skeleton_of_degenerate
/--
info: 'TopComb.mem_skeleton_of_degenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_skeleton_of_degenerate

#check @TopComb.filteredCochains
/--
info: 'TopComb.filteredCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filteredCochains

#check @TopComb.mem_filteredCochains
/--
info: 'TopComb.mem_filteredCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_filteredCochains

#check @TopComb.filteredCochains_anti
/--
info: 'TopComb.filteredCochains_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.filteredCochains_anti

#check @TopComb.simplexCobd_mem_filteredCochains
/--
info: 'TopComb.simplexCobd_mem_filteredCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd_mem_filteredCochains

#check @TopComb.mem_filteredCochains_of_vanishesOn
/--
info: 'TopComb.mem_filteredCochains_of_vanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_filteredCochains_of_vanishesOn

#check @TopComb.SimplexChart
/--
info: 'TopComb.SimplexChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart

#check @TopComb.SimplexChart.pull
/--
info: 'TopComb.SimplexChart.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.pull

#check @TopComb.SimplexChart.pull_cobd
/--
info: 'TopComb.SimplexChart.pull_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.pull_cobd

#check @TopComb.SimplexChart.vanishesOn_pull
/--
info: 'TopComb.SimplexChart.vanishesOn_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.vanishesOn_pull

#check @TopComb.SimplexChart.pull_eq_zero
/--
info: 'TopComb.SimplexChart.pull_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.pull_eq_zero

#check @TopComb.SimplexChart.pull_eq_zero_of_degenerate
/--
info: 'TopComb.SimplexChart.pull_eq_zero_of_degenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.pull_eq_zero_of_degenerate

#check @TopComb.SimplexChart.face
/--
info: 'TopComb.SimplexChart.face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.face

#check @TopComb.SimplexChart.pull_face
/--
info: 'TopComb.SimplexChart.pull_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.pull_face

#check @TopComb.SimplexChart.simplexCobd_shuffleValue_pull
/--
info: 'TopComb.SimplexChart.simplexCobd_shuffleValue_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.simplexCobd_shuffleValue_pull

#check @TopComb.SimplexChart.shuffleValue_pull_mem
/--
info: 'TopComb.SimplexChart.shuffleValue_pull_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.shuffleValue_pull_mem

#check @TopComb.SimplexChart.valueClass
/--
info: 'TopComb.SimplexChart.valueClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass

#check @TopComb.SimplexChart.valueClass_apply
/--
info: 'TopComb.SimplexChart.valueClass_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_apply

#check @TopComb.SimplexChart.valueClass_eq_zero_iff
/--
info: 'TopComb.SimplexChart.valueClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_eq_zero_iff

#check @TopComb.SimplexChart.valueClass_eq_zero_of_vanishesOn
/--
info: 'TopComb.SimplexChart.valueClass_eq_zero_of_vanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_eq_zero_of_vanishesOn

#check @TopComb.SimplexChart.valueClass_eq_zero_of_degenerate
/--
info: 'TopComb.SimplexChart.valueClass_eq_zero_of_degenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_eq_zero_of_degenerate

#check @TopComb.SimplexChart.cobdElt
/--
info: 'TopComb.SimplexChart.cobdElt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.cobdElt

#check @TopComb.SimplexChart.valueClass_cobd
/--
info: 'TopComb.SimplexChart.valueClass_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexChart.valueClass_cobd

#check @TopComb.simplexCobd
/--
info: 'TopComb.simplexCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd

#check @TopComb.simplexCobd_apply
/--
info: 'TopComb.simplexCobd_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd_apply

#check @TopComb.simplexCobd_comp
/--
info: 'TopComb.simplexCobd_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd_comp

#check @TopComb.chainEval
/--
info: 'TopComb.chainEval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval

#check @TopComb.chainEval_ι
/--
info: 'TopComb.chainEval_ι' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_ι

#check @TopComb.chainEval_add
/--
info: 'TopComb.chainEval_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_add

#check @TopComb.chainEval_zsmul
/--
info: 'TopComb.chainEval_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_zsmul

#check @TopComb.chainEval_sum
/--
info: 'TopComb.chainEval_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_sum

#check @TopComb.chainEval_fun_add
/--
info: 'TopComb.chainEval_fun_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_fun_add

#check @TopComb.chainEval_fun_smul
/--
info: 'TopComb.chainEval_fun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_fun_smul

#check @TopComb.chainEval_comp
/--
info: 'TopComb.chainEval_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_comp

#check @TopComb.chainEval_map
/--
info: 'TopComb.chainEval_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_map

#check @TopComb.chainEval_d
/--
info: 'TopComb.chainEval_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_d

#check @TopComb.chainEval_eq_zero
/--
info: 'TopComb.chainEval_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_eq_zero

#check @TopComb.simplexCobd_simplexCobd
/--
info: 'TopComb.simplexCobd_simplexCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCobd_simplexCobd

#check @TopComb.VanishesOn
/--
info: 'TopComb.VanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn

#check @TopComb.VanishesOn.cobd
/--
info: 'TopComb.VanishesOn.cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.cobd

#check @TopComb.VanishesOn.add
/--
info: 'TopComb.VanishesOn.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.add

#check @TopComb.VanishesOn.sub
/--
info: 'TopComb.VanishesOn.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.sub

#check @TopComb.VanishesOn.smul
/--
info: 'TopComb.VanishesOn.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.smul

#check @TopComb.VanishesOn.mono
/--
info: 'TopComb.VanishesOn.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishesOn.mono

#check @TopComb.IsRelCobd
/--
info: 'TopComb.IsRelCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd

#check @TopComb.isRelCobd_zero
/--
info: 'TopComb.isRelCobd_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRelCobd_zero

#check @TopComb.IsRelCobd.add
/--
info: 'TopComb.IsRelCobd.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.add

#check @TopComb.IsRelCobd.smul
/--
info: 'TopComb.IsRelCobd.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.smul

#check @TopComb.IsRelCobd.neg
/--
info: 'TopComb.IsRelCobd.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.neg

#check @TopComb.IsRelCobd.sub
/--
info: 'TopComb.IsRelCobd.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.sub

#check @TopComb.IsRelCobd.zsmul
/--
info: 'TopComb.IsRelCobd.zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.zsmul

#check @TopComb.IsRelCobd.vanishesOn
/--
info: 'TopComb.IsRelCobd.vanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.vanishesOn

#check @TopComb.IsRelCobd.comp
/--
info: 'TopComb.IsRelCobd.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelCobd.comp

#check @TopComb.chainEval_homotopy
/--
info: 'TopComb.chainEval_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainEval_homotopy

#check @TopComb.isRelCobd_of_contraction
/--
info: 'TopComb.isRelCobd_of_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRelCobd_of_contraction

#check @TopComb.relCochains
/--
info: 'TopComb.relCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relCochains

#check @TopComb.pairSub
/--
info: 'TopComb.pairSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairSub

#check @TopComb.mem_pairSub
/--
info: 'TopComb.mem_pairSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pairSub

#check @TopComb.relValues
/--
info: 'TopComb.relValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues

#check @TopComb.relValues_apply
/--
info: 'TopComb.relValues_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_apply

#check @TopComb.relValues_injective
/--
info: 'TopComb.relValues_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_injective

#check @TopComb.vanishesOn_relValues
/--
info: 'TopComb.vanishesOn_relValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishesOn_relValues

#check @TopComb.exists_relValues_eq
/--
info: 'TopComb.exists_relValues_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relValues_eq

#check @TopComb.relValues_d
/--
info: 'TopComb.relValues_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_d

#check @TopComb.relValues_map
/--
info: 'TopComb.relValues_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_map

#check @TopComb.isRelCobd_relValues_iff
/--
info: 'TopComb.isRelCobd_relValues_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRelCobd_relValues_iff

#check @TopComb.relCocycles
/--
info: 'TopComb.relCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relCocycles

#check @TopComb.mem_relCocycles
/--
info: 'TopComb.mem_relCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_relCocycles

#check @TopComb.relValues_mem_relCocycles_iff
/--
info: 'TopComb.relValues_mem_relCocycles_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_mem_relCocycles_iff

#check @TopComb.ofRelValues
/--
info: 'TopComb.ofRelValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofRelValues

#check @TopComb.relValues_ofRelValues
/--
info: 'TopComb.relValues_ofRelValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_ofRelValues

#check @TopComb.ofRelValues_relValues
/--
info: 'TopComb.ofRelValues_relValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofRelValues_relValues

#check @TopComb.d_ofRelValues
/--
info: 'TopComb.d_ofRelValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_ofRelValues

#check @TopComb.relClass
/--
info: 'TopComb.relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relClass

#check @TopComb.relClass_relValues
/--
info: 'TopComb.relClass_relValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relClass_relValues

#check @TopComb.surjective_relClass
/--
info: 'TopComb.surjective_relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_relClass

#check @TopComb.relClass_eq_zero_iff
/--
info: 'TopComb.relClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relClass_eq_zero_iff

#check @TopComb.relClass_eq_iff
/--
info: 'TopComb.relClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relClass_eq_iff

#check @TopComb.comp_mem_relCocycles
/--
info: 'TopComb.comp_mem_relCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comp_mem_relCocycles

#check @TopComb.homologyMap_relClass
/--
info: 'TopComb.homologyMap_relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_relClass

#check @TopComb.JoinBorel.columnSection
/--
info: 'TopComb.JoinBorel.columnSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.columnSection

#check @TopComb.JoinBorel.mk_columnSection
/--
info: 'TopComb.JoinBorel.mk_columnSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mk_columnSection

#check @TopComb.JoinBorel.columnSection_mk
/--
info: 'TopComb.JoinBorel.columnSection_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.columnSection_mk

#check @TopComb.JoinBorel.columnLabel_columnSection
/--
info: 'TopComb.JoinBorel.columnLabel_columnSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.columnLabel_columnSection

#check @TopComb.JoinBorel.columnSection_columnLabel
/--
info: 'TopComb.JoinBorel.columnSection_columnLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.columnSection_columnLabel

#check @TopComb.JoinBorel.continuous_columnSection
/--
info: 'TopComb.JoinBorel.continuous_columnSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.continuous_columnSection

#check @TopComb.JoinBorel.LiftSpace
/--
info: 'TopComb.JoinBorel.LiftSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.LiftSpace

#check @TopComb.JoinBorel.liftTrivialization
/--
info: 'TopComb.JoinBorel.liftTrivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.liftTrivialization

#check @TopComb.JoinBorel.exists_lift
/--
info: 'TopComb.JoinBorel.exists_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_lift

#check @TopComb.JoinBorel.exists_continuous_smul_eq
/--
info: 'TopComb.JoinBorel.exists_continuous_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_continuous_smul_eq

#check @TopComb.TopSimplex
/--
info: 'TopComb.TopSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopSimplex

#check @TopComb.affineMap
/--
info: 'TopComb.affineMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affineMap

#check @TopComb.singularSimplex
/--
info: 'TopComb.singularSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSimplex

#check @TopComb.singularSimplex_map
/--
info: 'TopComb.singularSimplex_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSimplex_map

#check @TopComb.singularSimplex_toSSet_map
/--
info: 'TopComb.singularSimplex_toSSet_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSimplex_toSSet_map

#check @TopComb.mem_pairSub_toSSetPair
/--
info: 'TopComb.mem_pairSub_toSSetPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pairSub_toSSetPair

#check @TopComb.productSimplexMap
/--
info: 'TopComb.productSimplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productSimplexMap

#check @TopComb.singularSimplex_productSimplexMap
/--
info: 'TopComb.singularSimplex_productSimplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSimplex_productSimplexMap

#check @TopComb.singularChart
/--
info: 'TopComb.singularChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularChart

#check @TopComb.valueClass_singularChart_comp
/--
info: 'TopComb.valueClass_singularChart_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueClass_singularChart_comp

#check @TopComb.intervalProductPair
/--
info: 'TopComb.intervalProductPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalProductPair

#check @TopComb.intervalProductIncl
/--
info: 'TopComb.intervalProductIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalProductIncl

#check @TopComb.singularCohomologyMap_intervalProductIncl
/--
info: 'TopComb.singularCohomologyMap_intervalProductIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_intervalProductIncl

#check @TopComb.valueClass_singularChart_eq_of_homotopy
/--
info: 'TopComb.valueClass_singularChart_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueClass_singularChart_eq_of_homotopy

#check @TopComb.skeletalPair
/--
info: 'TopComb.skeletalPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalPair

#check @TopComb.skeletalStage_mono
/--
info: 'TopComb.skeletalStage_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalStage_mono

#check @TopComb.skeletalPairMap
/--
info: 'TopComb.skeletalPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalPairMap

#check @TopComb.surjective_restrict
/--
info: 'TopComb.surjective_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_restrict

#check @TopComb.skeletalTower
/--
info: 'TopComb.skeletalTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalTower

#check @TopComb.skeletalTower_res_eq_zero_iff
/--
info: 'TopComb.skeletalTower_res_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletalTower_res_eq_zero_iff

#check @TopComb.relValues_mem_filteredCochains_iff
/--
info: 'TopComb.relValues_mem_filteredCochains_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relValues_mem_filteredCochains_iff

#check @TopComb.eq_zero_of_vanishesOn_stageSub
/--
info: 'TopComb.eq_zero_of_vanishesOn_stageSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_vanishesOn_stageSub

#check @TopComb.isZero_skeletalTower_obj
/--
info: 'TopComb.isZero_skeletalTower_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_skeletalTower_obj

#check @TopComb.moduleCochainsFunctor
/--
info: 'TopComb.moduleCochainsFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleCochainsFunctor

#check @TopComb.coefficientFunctor
/--
info: 'TopComb.coefficientFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coefficientFunctor

#check @TopComb.JoinBorel.nonempty_secondPageEquiv_zero
/--
info: 'TopComb.JoinBorel.nonempty_secondPageEquiv_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.nonempty_secondPageEquiv_zero

#check @TopComb.JoinBorel.nonempty_secondPageEquiv_tensor
/--
info: 'TopComb.JoinBorel.nonempty_secondPageEquiv_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.nonempty_secondPageEquiv_tensor
