module

import TopComb.TransformationGroups.BundleExercises.TwistedFamilies
import TopComb.TransformationGroups.BundleExercises.UniversalTwistedBundles
import TopComb.TransformationGroups.BundleExercises.GraphSubgroups
import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups
import TopComb.TransformationGroups.BundleExercises.HomomorphismBundles
import TopComb.TransformationGroups.BundleExercises.FreeBaseEquivalence
import TopComb.TransformationGroups.BundleExercises.ShrinkableBundles
import TopComb.TransformationGroups.BundleExercises.ProductBundles
import TopComb.TransformationGroups.BundleExercises.NormalSubgroupFibration
import TopComb.TransformationGroups.OrbitCategoryOrder.EndomorphismsIso
import TopComb.TransformationGroups.OrbitCategoryOrder.SubgroupInduction
import TopComb.TransformationGroups.OrbitCategoryOrder.SimplyConnectedFixedPoints
import TopComb.Algebra.CategoryModuleProducts.FreeRank
import TopComb.Algebra.CategoryModuleProducts.ProjectiveCriteria
import TopComb.Algebra.CategoryModuleProducts.BurnsideComparison

/-! Bundles with a group of automorphisms, orbit categories and free modules over categories:
the declarations of `BundleExercises`, `OrbitCategoryOrder` and `CategoryModuleProducts`. Each
`#print axioms` is guarded to list only axioms among Lean's three standard ones. -/

#check TopComb.BundleChart.congrBase
/--
info: 'TopComb.BundleChart.congrBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.congrBase

#check TopComb.HasEquivariantCharts.congrBase
/--
info: 'TopComb.HasEquivariantCharts.congrBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.congrBase

#check TopComb.TwistedBundle.semidirectAction
/--
info: 'TopComb.TwistedBundle.semidirectAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.semidirectAction

#check TopComb.TwistedBundle.semidirectAction_apply
/--
info: 'TopComb.TwistedBundle.semidirectAction_apply' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.semidirectAction_apply

#check TopComb.TwistedBundle.semidirectAction_inl
/--
info: 'TopComb.TwistedBundle.semidirectAction_inl' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.semidirectAction_inl

#check TopComb.TwistedBundle.semidirectAction_inr
/--
info: 'TopComb.TwistedBundle.semidirectAction_inr' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.semidirectAction_inr

#check TopComb.TwistedBundle.orbitBaseAction
/--
info: 'TopComb.TwistedBundle.orbitBaseAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.orbitBaseAction

#check TopComb.TwistedBundle.continuousSMul_semidirectAction
/--
info: 'TopComb.TwistedBundle.continuousSMul_semidirectAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuousSMul_semidirectAction

#check TopComb.TwistedBundle.graphFamily
/--
info: 'TopComb.TwistedBundle.graphFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.graphFamily

#check TopComb.TwistedBundle.graph_mem_graphFamily
/--
info: 'TopComb.TwistedBundle.graph_mem_graphFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.graph_mem_graphFamily

#check TopComb.TwistedBundle.isFamilyNumerable_joinTotal
/--
info: 'TopComb.TwistedBundle.isFamilyNumerable_joinTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isFamilyNumerable_joinTotal

#check TopComb.TwistedBundle.isFamilyNumerable_iff_nonempty_joinMap
/--
info: 'TopComb.TwistedBundle.isFamilyNumerable_iff_nonempty_joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isFamilyNumerable_iff_nonempty_joinMap

#check TopComb.TwistedBundleMap
/-- info: 'TopComb.TwistedBundleMap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap

#check TopComb.TwistedBundleMap.id
/-- info: 'TopComb.TwistedBundleMap.id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.id

#check TopComb.TwistedBundleMap.comp
/--
info: 'TopComb.TwistedBundleMap.comp' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.comp

#check TopComb.TwistedBundleMap.Homotopic
/--
info: 'TopComb.TwistedBundleMap.Homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.Homotopic

#check TopComb.TwistedBundleMap.Homotopic.base
/--
info: 'TopComb.TwistedBundleMap.Homotopic.base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundleMap.Homotopic.base

#check TopComb.IsTwistedBundle.exists_baseFamily
/--
info: 'TopComb.IsTwistedBundle.exists_baseFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_baseFamily

#check TopComb.IsTwistedBundle.exists_bundleMap
/--
info: 'TopComb.IsTwistedBundle.exists_bundleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_bundleMap

#check TopComb.IsTwistedBundle.homotopic_of
/--
info: 'TopComb.IsTwistedBundle.homotopic_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.homotopic_of

#check TopComb.IsTwistedBundle.action_inl
/--
info: 'TopComb.IsTwistedBundle.action_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.action_inl

#check TopComb.IsTwistedBundle.action_inr
/--
info: 'TopComb.IsTwistedBundle.action_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.action_inr

#check TopComb.IsTwistedBundle.equivariantMap
/--
info: 'TopComb.IsTwistedBundle.equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.equivariantMap

#check TopComb.IsTwistedBundle.exists_bundleMap_of_equivariantMap
/--
info: 'TopComb.IsTwistedBundle.exists_bundleMap_of_equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_bundleMap_of_equivariantMap

#check TopComb.IsTwistedBundle.homotopic_iff
/--
info: 'TopComb.IsTwistedBundle.homotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.homotopic_iff

#check TopComb.IsTwistedBundle.isNumerable_of_bundleMap
/--
info: 'TopComb.IsTwistedBundle.isNumerable_of_bundleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isNumerable_of_bundleMap

#check TopComb.IsTwistedBundle.isNumerable_iff_isFamilyNumerable
/--
info: 'TopComb.IsTwistedBundle.isNumerable_iff_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isNumerable_iff_isFamilyNumerable

#check TopComb.TwistedBundle.hasEquivariantCharts_of_isFamilyNumerable
/--
info: 'TopComb.TwistedBundle.hasEquivariantCharts_of_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.hasEquivariantCharts_of_isFamilyNumerable

#check TopComb.TwistedBundle.isTwistedBundle_of_isFamilyNumerable
/--
info: 'TopComb.TwistedBundle.isTwistedBundle_of_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isTwistedBundle_of_isFamilyNumerable

#check TopComb.TwistedBundle.isTwistedBundle_orbitProj
/--
info: 'TopComb.TwistedBundle.isTwistedBundle_orbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isTwistedBundle_orbitProj

#check TopComb.TwistedBundle.semidirectAction_left_right
/--
info: 'TopComb.TwistedBundle.semidirectAction_left_right' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.semidirectAction_left_right

#check TopComb.TwistedBundle.continuousSMul_leftAction
/--
info: 'TopComb.TwistedBundle.continuousSMul_leftAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuousSMul_leftAction

#check TopComb.TwistedBundle.continuousSMul_rightAction
/--
info: 'TopComb.TwistedBundle.continuousSMul_rightAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuousSMul_rightAction

#check TopComb.IsTwistedBundle.IsUniversal
/--
info: 'TopComb.IsTwistedBundle.IsUniversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal

#check TopComb.IsTwistedBundle.IsUniversal.isNumerable
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.isNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.isNumerable

#check TopComb.IsTwistedBundle.IsUniversal.nonempty_map_and_homotopic
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.nonempty_map_and_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.nonempty_map_and_homotopic

#check TopComb.IsTwistedBundle.nonempty_bundleMap_and_homotopic
/--
info: 'TopComb.IsTwistedBundle.nonempty_bundleMap_and_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.nonempty_bundleMap_and_homotopic

#check TopComb.IsTwistedBundle.isUniversal_iff
/--
info: 'TopComb.IsTwistedBundle.isUniversal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isUniversal_iff

#check TopComb.IsTwistedBundle.IsUniversal.subgroupContractible
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.subgroupContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.subgroupContractible

#check TopComb.IsTwistedBundle.IsUniversal.nonempty_bundleMap
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.nonempty_bundleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.nonempty_bundleMap

#check TopComb.IsTwistedBundle.IsUniversal.homotopic
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.homotopic

#check TopComb.IsTwistedBundle.IsUniversal.exists_inverse
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_inverse

#check TopComb.IsTwistedBundle.IsUniversal.nonempty_base_equiv
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.nonempty_base_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.nonempty_base_equiv

#check TopComb.TwistedBundle.subgroupContractible_joinTotal
/--
info: 'TopComb.TwistedBundle.subgroupContractible_joinTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.subgroupContractible_joinTotal

#check TopComb.TwistedBundle.isUniversal_joinProj
/--
info: 'TopComb.TwistedBundle.isUniversal_joinProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isUniversal_joinProj

#check TopComb.TwistedBundle.graph_mem
/--
info: 'TopComb.TwistedBundle.graph_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.graph_mem

#check TopComb.TwistedBundle.eq_one_of_inl_mem
/--
info: 'TopComb.TwistedBundle.eq_one_of_inl_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.eq_one_of_inl_mem

#check TopComb.TwistedBundle.isClosed_of_mem_graphFamily
/--
info: 'TopComb.TwistedBundle.isClosed_of_mem_graphFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isClosed_of_mem_graphFamily

#check TopComb.TwistedBundle.exists_eq_graph
/--
info: 'TopComb.TwistedBundle.exists_eq_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_eq_graph

#check TopComb.TwistedBundle.mem_graphFamily_iff
/--
info: 'TopComb.TwistedBundle.mem_graphFamily_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.mem_graphFamily_iff

#check TopComb.TwistedBundle.free_iff
/--
info: 'TopComb.TwistedBundle.free_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.free_iff

#check TopComb.TwistedBundle.mem_graphFamily_iff_free
/--
info: 'TopComb.TwistedBundle.mem_graphFamily_iff_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.mem_graphFamily_iff_free

#check TopComb.TwistedBundle.inf_mem_graphFamily
/--
info: 'TopComb.TwistedBundle.inf_mem_graphFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.inf_mem_graphFamily

#check TopComb.TwistedBundle.exists_isUniversal_orbitProj
/--
info: 'TopComb.TwistedBundle.exists_isUniversal_orbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_isUniversal_orbitProj

#check TopComb.TwistedBundle.isUniversal_familyClassifyingSpace
/--
info: 'TopComb.TwistedBundle.isUniversal_familyClassifyingSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isUniversal_familyClassifyingSpace

#check TopComb.isNumerablePrincipal_iff_isFamilyNumerable
/--
info: 'TopComb.isNumerablePrincipal_iff_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerablePrincipal_iff_isFamilyNumerable

#check TopComb.MilnorJoin.IsNumerablePrincipal.comap
/--
info: 'TopComb.MilnorJoin.IsNumerablePrincipal.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.IsNumerablePrincipal.comap

#check TopComb.isNumerablePrincipal_milnorJoin
/--
info: 'TopComb.isNumerablePrincipal_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerablePrincipal_milnorJoin

#check TopComb.hasEquivariantCharts_of_numerable
/--
info: 'TopComb.hasEquivariantCharts_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_of_numerable

#check TopComb.subgroupContractible_bot_iff
/--
info: 'TopComb.subgroupContractible_bot_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupContractible_bot_iff

#check TopComb.IsUniversalPrincipal
/--
info: 'TopComb.IsUniversalPrincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsUniversalPrincipal

#check TopComb.nonempty_map_and_homotopic_of_contractible
/--
info: 'TopComb.nonempty_map_and_homotopic_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_map_and_homotopic_of_contractible

#check TopComb.isUniversalPrincipal_iff
/--
info: 'TopComb.isUniversalPrincipal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUniversalPrincipal_iff

#check TopComb.isUniversalPrincipal_milnorJoin
/--
info: 'TopComb.isUniversalPrincipal_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUniversalPrincipal_milnorJoin

#check TopComb.IsUniversalPrincipal.nonempty_equiv
/--
info: 'TopComb.IsUniversalPrincipal.nonempty_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsUniversalPrincipal.nonempty_equiv

#check TopComb.cosetRightAction
/--
info: 'TopComb.cosetRightAction' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetRightAction

#check TopComb.exists_section_of_hasLocalSection
/--
info: 'TopComb.exists_section_of_hasLocalSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_of_hasLocalSection

#check TopComb.hasEquivariantCharts_coset_iff
/--
info: 'TopComb.hasEquivariantCharts_coset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_coset_iff

#check TopComb.exists_subgroupCoordinate
/--
info: 'TopComb.exists_subgroupCoordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subgroupCoordinate

#check TopComb.isNumerablePrincipal_coset_iff
/--
info: 'TopComb.isNumerablePrincipal_coset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerablePrincipal_coset_iff

#check TopComb.BundleChart.congrTotal
/--
info: 'TopComb.BundleChart.congrTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.congrTotal

#check TopComb.IsStructureBundle.congrTotal
/--
info: 'TopComb.IsStructureBundle.congrTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStructureBundle.congrTotal

#check TopComb.subgroup_smul_def'
/--
info: 'TopComb.subgroup_smul_def'' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroup_smul_def'

#check TopComb.HasEquivariantCharts.restrictSubgroup
/--
info: 'TopComb.HasEquivariantCharts.restrictSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.restrictSubgroup

#check TopComb.MilnorJoin.IsNumerablePrincipal.restrictSubgroup
/--
info: 'TopComb.MilnorJoin.IsNumerablePrincipal.restrictSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.IsNumerablePrincipal.restrictSubgroup

#check TopComb.IsUniversalPrincipal.restrictSubgroup
/--
info: 'TopComb.IsUniversalPrincipal.restrictSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsUniversalPrincipal.restrictSubgroup

#check TopComb.orbitQuotientProj
/--
info: 'TopComb.orbitQuotientProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitQuotientProj

#check TopComb.orbitQuotientCharts
/--
info: 'TopComb.orbitQuotientCharts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitQuotientCharts

#check TopComb.HasEquivariantCharts.isStructureBundle_orbitQuotient
/--
info: 'TopComb.HasEquivariantCharts.isStructureBundle_orbitQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isStructureBundle_orbitQuotient

#check TopComb.TwistedBundle.cylinderLeftAction
/--
info: 'TopComb.TwistedBundle.cylinderLeftAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.cylinderLeftAction

#check TopComb.TwistedBundle.cylinderHomAction
/--
info: 'TopComb.TwistedBundle.cylinderHomAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.cylinderHomAction

#check TopComb.TwistedBundle.intervalTrivialAction
/--
info: 'TopComb.TwistedBundle.intervalTrivialAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.intervalTrivialAction

#check TopComb.TwistedBundle.exists_isNumerable_homomorphismBundle
/--
info: 'TopComb.TwistedBundle.exists_isNumerable_homomorphismBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_isNumerable_homomorphismBundle

#check TopComb.TwistedBundle.exists_conj_of_homotopy_of_transport
/--
info: 'TopComb.TwistedBundle.exists_conj_of_homotopy_of_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_conj_of_homotopy_of_transport

#check TopComb.NumerablePrincipalBundle
/--
info: 'TopComb.NumerablePrincipalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle

#check TopComb.NumerablePrincipalBundle.Hom
/--
info: 'TopComb.NumerablePrincipalBundle.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle.Hom

#check TopComb.NumerablePrincipalBundle.hom_ext
/--
info: 'TopComb.NumerablePrincipalBundle.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle.hom_ext

#check TopComb.NumerablePrincipalBundle.comp_toMap
/--
info: 'TopComb.NumerablePrincipalBundle.comp_toMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle.comp_toMap

#check TopComb.NumerablePrincipalBundle.id_toMap
/--
info: 'TopComb.NumerablePrincipalBundle.id_toMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle.id_toMap

#check TopComb.NumerablePrincipalBundle.isoOfHomeomorph
/--
info: 'TopComb.NumerablePrincipalBundle.isoOfHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle.isoOfHomeomorph

#check TopComb.EquivariantPrincipalBundle
/--
info: 'TopComb.EquivariantPrincipalBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle

#check TopComb.EquivariantPrincipalBundle.Hom
/--
info: 'TopComb.EquivariantPrincipalBundle.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.Hom

#check TopComb.EquivariantPrincipalBundle.hom_ext
/--
info: 'TopComb.EquivariantPrincipalBundle.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.hom_ext

#check TopComb.EquivariantPrincipalBundle.orbitBundle
/--
info: 'TopComb.EquivariantPrincipalBundle.orbitBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.orbitBundle

#check TopComb.EquivariantPrincipalBundle.orbitBundleFunctor
/--
info: 'TopComb.EquivariantPrincipalBundle.orbitBundleFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.orbitBundleFunctor

#check TopComb.EquivariantPrincipalBundle.hasEquivariantCharts_orbitMap
/--
info: 'TopComb.EquivariantPrincipalBundle.hasEquivariantCharts_orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.hasEquivariantCharts_orbitMap

#check TopComb.EquivariantPrincipalBundle.exists_orbitPullbackHomeomorph
/--
info: 'TopComb.EquivariantPrincipalBundle.exists_orbitPullbackHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.exists_orbitPullbackHomeomorph

#check TopComb.EquivariantPrincipalBundle.bot_mem_graphFamily
/--
info: 'TopComb.EquivariantPrincipalBundle.bot_mem_graphFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.bot_mem_graphFamily

#check TopComb.EquivariantPrincipalBundle.isFamilyNumerable_bot_of_maps
/--
info: 'TopComb.EquivariantPrincipalBundle.isFamilyNumerable_bot_of_maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.isFamilyNumerable_bot_of_maps

#check TopComb.EquivariantPrincipalBundle.ofOrbit
/--
info: 'TopComb.EquivariantPrincipalBundle.ofOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.ofOrbit

#check TopComb.EquivariantPrincipalBundle.nonempty_iso_orbitBundle_ofOrbit
/--
info: 'TopComb.EquivariantPrincipalBundle.nonempty_iso_orbitBundle_ofOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.nonempty_iso_orbitBundle_ofOrbit

#check TopComb.EquivariantPrincipalBundle.isEquivalence_orbitBundleFunctor
/--
info: 'TopComb.EquivariantPrincipalBundle.isEquivalence_orbitBundleFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantPrincipalBundle.isEquivalence_orbitBundleFunctor

#check TopComb.IsTwistedBundle.localProductLeft
/--
info: 'TopComb.IsTwistedBundle.localProductLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localProductLeft

#check TopComb.IsTwistedBundle.localProductRight
/--
info: 'TopComb.IsTwistedBundle.localProductRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localProductRight

#check TopComb.IsTwistedBundle.localProduct_twist
/--
info: 'TopComb.IsTwistedBundle.localProduct_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localProduct_twist

#check TopComb.IsTwistedBundle.LocalAssociated
/--
info: 'TopComb.IsTwistedBundle.LocalAssociated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.LocalAssociated

#check TopComb.IsTwistedBundle.localClass
/--
info: 'TopComb.IsTwistedBundle.localClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localClass

#check TopComb.IsTwistedBundle.localAssociatedProj
/--
info: 'TopComb.IsTwistedBundle.localAssociatedProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localAssociatedProj

#check TopComb.IsTwistedBundle.localAssociatedAction
/--
info: 'TopComb.IsTwistedBundle.localAssociatedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localAssociatedAction

#check TopComb.IsTwistedBundle.IsLocallyShrinkable
/--
info: 'TopComb.IsTwistedBundle.IsLocallyShrinkable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsLocallyShrinkable

#check TopComb.IsTwistedBundle.localClass_smul_left
/--
info: 'TopComb.IsTwistedBundle.localClass_smul_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localClass_smul_left

#check TopComb.IsTwistedBundle.localClass_smul_right
/--
info: 'TopComb.IsTwistedBundle.localClass_smul_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localClass_smul_right

#check TopComb.IsTwistedBundle.localClass_smul
/--
info: 'TopComb.IsTwistedBundle.localClass_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.localClass_smul

#check TopComb.IsTwistedBundle.continuous_localClass
/--
info: 'TopComb.IsTwistedBundle.continuous_localClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.continuous_localClass

#check TopComb.IsTwistedBundle.isOpenQuotientMap_localClass
/--
info: 'TopComb.IsTwistedBundle.isOpenQuotientMap_localClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isOpenQuotientMap_localClass

#check TopComb.IsTwistedBundle.subgroupContractible_of_shrinkable
/--
info: 'TopComb.IsTwistedBundle.subgroupContractible_of_shrinkable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.subgroupContractible_of_shrinkable

#check TopComb.IsTwistedBundle.shrinkable_of_subgroupContractible
/--
info: 'TopComb.IsTwistedBundle.shrinkable_of_subgroupContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.shrinkable_of_subgroupContractible

#check TopComb.IsTwistedBundle.isLocallyShrinkable_iff
/--
info: 'TopComb.IsTwistedBundle.isLocallyShrinkable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isLocallyShrinkable_iff

#check TopComb.IsTwistedBundle.IsLocallyShrinkable.nonempty_bundleMap_and_homotopic
/--
info: 'TopComb.IsTwistedBundle.IsLocallyShrinkable.nonempty_bundleMap_and_homotopic' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsLocallyShrinkable.nonempty_bundleMap_and_homotopic

#check TopComb.IsTwistedBundle.isUniversal_iff_isLocallyShrinkable
/--
info: 'TopComb.IsTwistedBundle.isUniversal_iff_isLocallyShrinkable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.isUniversal_iff_isLocallyShrinkable

#check TopComb.componentwiseAction
/--
info: 'TopComb.componentwiseAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentwiseAction

#check TopComb.IsFamilyNumerable.of_two_maps
/--
info: 'TopComb.IsFamilyNumerable.of_two_maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.of_two_maps

#check TopComb.TwistedBundle.prodFstHom
/--
info: 'TopComb.TwistedBundle.prodFstHom' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.prodFstHom

#check TopComb.TwistedBundle.prodSndHom
/--
info: 'TopComb.TwistedBundle.prodSndHom' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.prodSndHom

#check TopComb.TwistedBundle.continuous_prodFstHom
/--
info: 'TopComb.TwistedBundle.continuous_prodFstHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_prodFstHom

#check TopComb.TwistedBundle.continuous_prodSndHom
/--
info: 'TopComb.TwistedBundle.continuous_prodSndHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_prodSndHom

#check TopComb.TwistedBundle.map_prodFstHom_mem
/--
info: 'TopComb.TwistedBundle.map_prodFstHom_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.map_prodFstHom_mem

#check TopComb.TwistedBundle.map_prodSndHom_mem
/--
info: 'TopComb.TwistedBundle.map_prodSndHom_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.map_prodSndHom_mem

#check TopComb.TwistedBundle.isFamilyNumerable_quotient_prod
/--
info: 'TopComb.TwistedBundle.isFamilyNumerable_quotient_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isFamilyNumerable_quotient_prod

#check TopComb.exists_isNumerable_prod
/--
info: 'TopComb.exists_isNumerable_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isNumerable_prod

#check TopComb.exists_isUniversal_prod
/--
info: 'TopComb.exists_isUniversal_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUniversal_prod

#check TopComb.quotientProdAction
/--
info: 'TopComb.quotientProdAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdAction

#check TopComb.QuotientProdOrbit
/--
info: 'TopComb.QuotientProdOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientProdOrbit

#check TopComb.quotientProdMk
/--
info: 'TopComb.quotientProdMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdMk

#check TopComb.quotientProdMk_surjective
/--
info: 'TopComb.quotientProdMk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdMk_surjective

#check TopComb.quotientProdMk_eq_iff
/--
info: 'TopComb.quotientProdMk_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdMk_eq_iff

#check TopComb.quotientProdProj
/--
info: 'TopComb.quotientProdProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdProj

#check TopComb.quotientProdProj_mk
/--
info: 'TopComb.quotientProdProj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdProj_mk

#check TopComb.isUniversalPrincipal_quotientProd
/--
info: 'TopComb.isUniversalPrincipal_quotientProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUniversalPrincipal_quotientProd

#check TopComb.continuous_quotientProdMk
/--
info: 'TopComb.continuous_quotientProdMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quotientProdMk

#check TopComb.continuousConstSMul_orbitQuotient
/--
info: 'TopComb.continuousConstSMul_orbitQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_orbitQuotient

#check TopComb.exists_quotientProdHomeomorph
/--
info: 'TopComb.exists_quotientProdHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quotientProdHomeomorph

#check TopComb.continuousSMul_orbitQuotient
/--
info: 'TopComb.continuousSMul_orbitQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_orbitQuotient

#check TopComb.isStructureBundle_quotientProd
/--
info: 'TopComb.isStructureBundle_quotientProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStructureBundle_quotientProd

#check TopComb.quotientProdInclusion
/--
info: 'TopComb.quotientProdInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProdInclusion

#check TopComb.range_quotientProdInclusion
/--
info: 'TopComb.range_quotientProdInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_quotientProdInclusion

#check TopComb.isEmbedding_quotientProdInclusion
/--
info: 'TopComb.isEmbedding_quotientProdInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_quotientProdInclusion

#check TopComb.isoClassPartialOrder
/--
info: 'TopComb.isoClassPartialOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isoClassPartialOrder

#check TopComb.isoClassPartialOrder_le_iff
/--
info: 'TopComb.isoClassPartialOrder_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isoClassPartialOrder_le_iff

#check TopComb.isEICategory_fullSubcategory
/--
info: 'TopComb.isEICategory_fullSubcategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEICategory_fullSubcategory

#check TopComb.isEICategory_orbitCat
/--
info: 'TopComb.isEICategory_orbitCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEICategory_orbitCat

#check TopComb.isEICategory_orbitOver
/--
info: 'TopComb.isEICategory_orbitOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEICategory_orbitOver

#check TopComb.isEICategory_transport
/--
info: 'TopComb.isEICategory_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEICategory_transport

#check TopComb.ComponentTransport.isIso_of_mem_normalizer
/--
info: 'TopComb.ComponentTransport.isIso_of_mem_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentTransport.isIso_of_mem_normalizer

#check TopComb.isEICategory_componentTransport
/--
info: 'TopComb.isEICategory_componentTransport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEICategory_componentTransport

#check TopComb.ComponentQuotient.exists_map_eq
/--
info: 'TopComb.ComponentQuotient.exists_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentQuotient.exists_map_eq

#check TopComb.isEICategory_componentQuotient
/--
info: 'TopComb.isEICategory_componentQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEICategory_componentQuotient

#check TopComb.OrbitComponent.nonempty_hom_mk_iff
/--
info: 'TopComb.OrbitComponent.nonempty_hom_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.nonempty_hom_mk_iff

#check TopComb.Transport.autEquiv
/--
info: 'TopComb.Transport.autEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transport.autEquiv

#check TopComb.ComponentTransport.componentStabilizer
/--
info: 'TopComb.ComponentTransport.componentStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentTransport.componentStabilizer

#check TopComb.ComponentTransport.autEquiv
/--
info: 'TopComb.ComponentTransport.autEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentTransport.autEquiv

#check TopComb.ComponentTransport.autEquiv_apply
/--
info: 'TopComb.ComponentTransport.autEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentTransport.autEquiv_apply

#check TopComb.ComponentTransport.mem_componentStabilizer_iff
/--
info: 'TopComb.ComponentTransport.mem_componentStabilizer_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentTransport.mem_componentStabilizer_iff

#check TopComb.ComponentQuotient.autHom
/--
info: 'TopComb.ComponentQuotient.autHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentQuotient.autHom

#check TopComb.ComponentQuotient.autHom_surjective
/--
info: 'TopComb.ComponentQuotient.autHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentQuotient.autHom_surjective

#check TopComb.ComponentQuotient.mem_ker_autHom
/--
info: 'TopComb.ComponentQuotient.mem_ker_autHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentQuotient.mem_ker_autHom

#check TopComb.ComponentQuotient.normal_centralizer
/--
info: 'TopComb.ComponentQuotient.normal_centralizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentQuotient.normal_centralizer

#check TopComb.ComponentQuotient.autEquiv
/--
info: 'TopComb.ComponentQuotient.autEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentQuotient.autEquiv

#check TopComb.DiscreteFundamental.indArrow_rel_of_rel
/--
info: 'TopComb.DiscreteFundamental.indArrow_rel_of_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.indArrow_rel_of_rel

#check TopComb.DiscreteFundamental.subgroupInduction
/--
info: 'TopComb.DiscreteFundamental.subgroupInduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.subgroupInduction

#check TopComb.DiscreteFundamental.subgroupInduction_obj_sub
/--
info: 'TopComb.DiscreteFundamental.subgroupInduction_obj_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.subgroupInduction_obj_sub

#check TopComb.DiscreteFundamental.subgroupInduction_obj_map
/--
info: 'TopComb.DiscreteFundamental.subgroupInduction_obj_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.subgroupInduction_obj_map

#check TopComb.DiscreteFundamental.subgroupInduction_map_arrow
/--
info: 'TopComb.DiscreteFundamental.subgroupInduction_map_arrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.subgroupInduction_map_arrow

#check TopComb.autoMap
/--
info: 'TopComb.autoMap' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autoMap

#check TopComb.autoHomotopicToId
/--
info: 'TopComb.autoHomotopicToId' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autoHomotopicToId

#check TopComb.autoHomotopicToId_normal
/--
info: 'TopComb.autoHomotopicToId_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autoHomotopicToId_normal

#check TopComb.AutoComponents
/--
info: 'TopComb.AutoComponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AutoComponents

#check TopComb.autoComponents_mk_eq_iff
/--
info: 'TopComb.autoComponents_mk_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.autoComponents_mk_eq_iff

#check TopComb.DiscreteFundamental.homotopic_iff_joined
/--
info: 'TopComb.DiscreteFundamental.homotopic_iff_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.homotopic_iff_joined

#check TopComb.DiscreteFundamental.homClass
/--
info: 'TopComb.DiscreteFundamental.homClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.homClass

#check TopComb.DiscreteFundamental.homClass_arrow
/--
info: 'TopComb.DiscreteFundamental.homClass_arrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.homClass_arrow

#check TopComb.DiscreteFundamental.simplyConnected_maps
/--
info: 'TopComb.DiscreteFundamental.simplyConnected_maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.simplyConnected_maps

#check TopComb.DiscreteFundamental.homClass_bijective
/--
info: 'TopComb.DiscreteFundamental.homClass_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.homClass_bijective

#check TopComb.DiscreteFundamental.isIso_of_base_injective
/--
info: 'TopComb.DiscreteFundamental.isIso_of_base_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.isIso_of_base_injective

#check TopComb.DiscreteFundamental.base_injective_of_isIso
/--
info: 'TopComb.DiscreteFundamental.base_injective_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.base_injective_of_isIso

#check TopComb.DiscreteFundamental.exists_autoComponents_mulEquiv
/--
info: 'TopComb.DiscreteFundamental.exists_autoComponents_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.exists_autoComponents_mulEquiv

#check TopComb.DiscreteFundamental.restrictBase
/--
info: 'TopComb.DiscreteFundamental.restrictBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.restrictBase

#check TopComb.DiscreteFundamental.inducedClass
/--
info: 'TopComb.DiscreteFundamental.inducedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.inducedClass

#check TopComb.DiscreteFundamental.inducedClass_arrow
/--
info: 'TopComb.DiscreteFundamental.inducedClass_arrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.inducedClass_arrow

#check TopComb.DiscreteFundamental.inducedClass_bijective
/--
info: 'TopComb.DiscreteFundamental.inducedClass_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.inducedClass_bijective

#check TopComb.DiscreteFundamental.expand_symm_apply_one
/--
info: 'TopComb.DiscreteFundamental.expand_symm_apply_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.expand_symm_apply_one

#check TopComb.DiscreteFundamental.restrictBase_comp
/--
info: 'TopComb.DiscreteFundamental.restrictBase_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.restrictBase_comp

#check TopComb.DiscreteFundamental.expand_comp_baseExpand
/--
info: 'TopComb.DiscreteFundamental.expand_comp_baseExpand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.expand_comp_baseExpand

#check TopComb.DiscreteFundamental.restrictBase_indArrow_comp
/--
info: 'TopComb.DiscreteFundamental.restrictBase_indArrow_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.restrictBase_indArrow_comp

#check TopComb.DiscreteFundamental.inducedClass_comp
/--
info: 'TopComb.DiscreteFundamental.inducedClass_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.inducedClass_comp

#check TopComb.DiscreteFundamental.inducedClass_map_comp
/--
info: 'TopComb.DiscreteFundamental.inducedClass_map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.inducedClass_map_comp

#check TopComb.DiscreteFundamental.injective_iff_stabilizer_eq
/--
info: 'TopComb.DiscreteFundamental.injective_iff_stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.injective_iff_stabilizer_eq

#check TopComb.DiscreteFundamental.injective_of_homotopic
/--
info: 'TopComb.DiscreteFundamental.injective_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.injective_of_homotopic

#check TopComb.DiscreteFundamental.mem_irreducibleArrows_iff
/--
info: 'TopComb.DiscreteFundamental.mem_irreducibleArrows_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.mem_irreducibleArrows_iff

#check TopComb.DiscreteFundamental.irreducibleClassEquiv
/--
info: 'TopComb.DiscreteFundamental.irreducibleClassEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.irreducibleClassEquiv

#check TopComb.DiscreteFundamental.index_of_simplyConnected
/--
info: 'TopComb.DiscreteFundamental.index_of_simplyConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.index_of_simplyConnected

#check TopComb.DiscreteFundamental.exists_irreducibleEquiv_equivariant
/--
info: 'TopComb.DiscreteFundamental.exists_irreducibleEquiv_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.exists_irreducibleEquiv_equivariant

#check TopComb.IsFreeCategoryModule.exists_family
/--
info: 'TopComb.IsFreeCategoryModule.exists_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCategoryModule.exists_family

#check TopComb.freeYonedaCocone
/--
info: 'TopComb.freeYonedaCocone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeYonedaCocone

#check TopComb.freeYonedaCoconeIsColimit
/--
info: 'TopComb.freeYonedaCoconeIsColimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeYonedaCoconeIsColimit

#check TopComb.colimFreeYonedaIso
/--
info: 'TopComb.colimFreeYonedaIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colimFreeYonedaIso

#check TopComb.colimFamilyEquiv
/--
info: 'TopComb.colimFamilyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colimFamilyEquiv

#check TopComb.colim_additive
/--
info: 'TopComb.colim_additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colim_additive

#check TopComb.IsFinitelyGeneratedCategoryModule.finite_colim
/--
info: 'TopComb.IsFinitelyGeneratedCategoryModule.finite_colim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFinitelyGeneratedCategoryModule.finite_colim

#check TopComb.IsFreeCategoryModule.free_colim
/--
info: 'TopComb.IsFreeCategoryModule.free_colim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCategoryModule.free_colim

#check TopComb.finite_of_isFinitelyGenerated
/--
info: 'TopComb.finite_of_isFinitelyGenerated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_of_isFinitelyGenerated

#check TopComb.EIKGroup.yonedaGen
/--
info: 'TopComb.EIKGroup.yonedaGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.yonedaGen

#check TopComb.EIKGroup.freeRank
/--
info: 'TopComb.EIKGroup.freeRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeRank

#check TopComb.EIKGroup.freeRank_cls
/--
info: 'TopComb.EIKGroup.freeRank_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeRank_cls

#check TopComb.EIKGroup.freeRank_yoneda
/--
info: 'TopComb.EIKGroup.freeRank_yoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeRank_yoneda

#check TopComb.EIKGroup.familyReindexIso
/--
info: 'TopComb.EIKGroup.familyReindexIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.familyReindexIso

#check TopComb.EIKGroup.optionSplitting
/--
info: 'TopComb.EIKGroup.optionSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.optionSplitting

#check TopComb.EIKGroup.mem_closure_yoneda
/--
info: 'TopComb.EIKGroup.mem_closure_yoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.mem_closure_yoneda

#check TopComb.EIKGroup.rankAt
/--
info: 'TopComb.EIKGroup.rankAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.rankAt

#check TopComb.EIKGroup.rankAt_yoneda
/--
info: 'TopComb.EIKGroup.rankAt_yoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.rankAt_yoneda

#check TopComb.EIKGroup.rankAt_yoneda_other
/--
info: 'TopComb.EIKGroup.rankAt_yoneda_other' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.rankAt_yoneda_other

#check TopComb.EIKGroup.rankAt_congr
/--
info: 'TopComb.EIKGroup.rankAt_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.rankAt_congr

#check TopComb.EIKGroup.yonedaSum
/--
info: 'TopComb.EIKGroup.yonedaSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.yonedaSum

#check TopComb.EIKGroup.yonedaSum_single
/--
info: 'TopComb.EIKGroup.yonedaSum_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.yonedaSum_single

#check TopComb.EIKGroup.rankAt_yonedaSum
/--
info: 'TopComb.EIKGroup.rankAt_yonedaSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.rankAt_yonedaSum

#check TopComb.EIKGroup.freeKZeroEquiv
/--
info: 'TopComb.EIKGroup.freeKZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeKZeroEquiv

#check TopComb.EIKGroup.freeKZeroEquiv_single
/--
info: 'TopComb.EIKGroup.freeKZeroEquiv_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeKZeroEquiv_single

#check TopComb.EIKGroup.freeKZeroEquiv_symm_apply
/--
info: 'TopComb.EIKGroup.freeKZeroEquiv_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeKZeroEquiv_symm_apply

#check TopComb.projective_iff_forall_splitting
/--
info: 'TopComb.projective_iff_forall_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_iff_forall_splitting

#check TopComb.projective_iff_forall_hom_shortExact
/--
info: 'TopComb.projective_iff_forall_hom_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_iff_forall_hom_shortExact

#check TopComb.exists_biprod_iso_of_retract
/--
info: 'TopComb.exists_biprod_iso_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_biprod_iso_of_retract

#check TopComb.enoughProjectives_categoryModule
/--
info: 'TopComb.enoughProjectives_categoryModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.enoughProjectives_categoryModule

#check TopComb.projective_iff_exists_free_summand
/--
info: 'TopComb.projective_iff_exists_free_summand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_iff_exists_free_summand

#check TopComb.finitelyGenerated_projective_iff
/--
info: 'TopComb.finitelyGenerated_projective_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finitelyGenerated_projective_iff

#check TopComb.exists_projective_not_exact_hom_to
/--
info: 'TopComb.exists_projective_not_exact_hom_to' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_projective_not_exact_hom_to

#check TopComb.isEICategory_pointCat
/--
info: 'TopComb.isEICategory_pointCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEICategory_pointCat

#check TopComb.EIKGroup.freeRank_pointCat_bijective
/--
info: 'TopComb.EIKGroup.freeRank_pointCat_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.freeRank_pointCat_bijective

#check TopComb.discreteOrbit
/--
info: 'TopComb.discreteOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteOrbit

#check TopComb.nonempty_discreteOrbit_iso_iff
/--
info: 'TopComb.nonempty_discreteOrbit_iso_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_discreteOrbit_iso_iff

#check TopComb.discreteOrbit_out_unique
/--
info: 'TopComb.discreteOrbit_out_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteOrbit_out_unique

#check TopComb.discreteOrbit_out_covers
/--
info: 'TopComb.discreteOrbit_out_covers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteOrbit_out_covers

#check TopComb.orbitCatFreeKZeroEquiv
/--
info: 'TopComb.orbitCatFreeKZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitCatFreeKZeroEquiv

#check TopComb.coeff_orbitCatFreeKZeroEquiv
/--
info: 'TopComb.coeff_orbitCatFreeKZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_orbitCatFreeKZeroEquiv

#check TopComb.orbitCatFreeKZeroEquiv_yoneda
/--
info: 'TopComb.orbitCatFreeKZeroEquiv_yoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitCatFreeKZeroEquiv_yoneda

#check TopComb.rankAt_orbitCatFreeKZeroEquiv_symm
/--
info: 'TopComb.rankAt_orbitCatFreeKZeroEquiv_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankAt_orbitCatFreeKZeroEquiv_symm
