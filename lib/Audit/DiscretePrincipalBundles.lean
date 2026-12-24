module

import TopComb.Covering.ClassifyingCW
import TopComb.Covering.ContractibleFreeExample
import TopComb.Covering.FreeCellularAction

/-! Principal bundles of discrete groups: charts and covering maps, pullbacks, the stages of the
universal space, equivariant maps to it, and the classification over CW complexes. -/

#check TopComb.HasEquivariantCharts.isQuotientCoveringMap
/--
info: 'TopComb.HasEquivariantCharts.isQuotientCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.isQuotientCoveringMap

#check IsQuotientCoveringMap.hasEquivariantCharts
/--
info: 'IsQuotientCoveringMap.hasEquivariantCharts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsQuotientCoveringMap.hasEquivariantCharts

#check TopComb.hasEquivariantCharts_iff_isQuotientCoveringMap
/--
info: 'TopComb.hasEquivariantCharts_iff_isQuotientCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_iff_isQuotientCoveringMap

#check IsFreeAction.isQuotientCoveringMap_of_finite
/--
info: 'IsFreeAction.isQuotientCoveringMap_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsFreeAction.isQuotientCoveringMap_of_finite

#check TopComb.BundlesIso
/--
info: 'TopComb.BundlesIso' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundlesIso

#check TopComb.BundlesIso.refl
/--
info: 'TopComb.BundlesIso.refl' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundlesIso.refl

#check TopComb.BundlesIso.symm
/--
info: 'TopComb.BundlesIso.symm' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundlesIso.symm

#check TopComb.BundlesIso.trans
/--
info: 'TopComb.BundlesIso.trans' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundlesIso.trans

#check TopComb.HasEquivariantCharts.exists_inducedBundle_homeomorph
/--
info: 'TopComb.HasEquivariantCharts.exists_inducedBundle_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_inducedBundle_homeomorph

#check TopComb.HasEquivariantCharts.bundlesIso_inducedBundle
/--
info: 'TopComb.HasEquivariantCharts.bundlesIso_inducedBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.bundlesIso_inducedBundle

#check TopComb.HasEquivariantCharts.bundlesIso_of_homotopic_of_discrete
/--
info: 'TopComb.HasEquivariantCharts.bundlesIso_of_homotopic_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.bundlesIso_of_homotopic_of_discrete

#check TopComb.HasEquivariantCharts.bundlesIso_of_homotopic
/--
info: 'TopComb.HasEquivariantCharts.bundlesIso_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.bundlesIso_of_homotopic

#check TopComb.HasEquivariantCharts.exists_homeomorph_prod_of_contractibleSpace_of_discrete
/--
info: 'TopComb.HasEquivariantCharts.exists_homeomorph_prod_of_contractibleSpace_of_discrete'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_homeomorph_prod_of_contractibleSpace_of_discrete

#check TopComb.joinStage
/--
info: 'TopComb.joinStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinStage

#check TopComb.mem_joinStage_iff
/--
info: 'TopComb.mem_joinStage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_joinStage_iff

#check TopComb.joinStage_mono
/--
info: 'TopComb.joinStage_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinStage_mono

#check TopComb.exists_mem_joinStage
/--
info: 'TopComb.exists_mem_joinStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_joinStage

#check TopComb.iUnion_joinStage
/--
info: 'TopComb.iUnion_joinStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iUnion_joinStage

#check TopComb.joinStageVertex
/--
info: 'TopComb.joinStageVertex' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinStageVertex

#check TopComb.mem_map_joinStageVertex_iff
/--
info: 'TopComb.mem_map_joinStageVertex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_map_joinStageVertex_iff

#check TopComb.support_mem_map_joinStageVertex_iff
/--
info: 'TopComb.support_mem_map_joinStageVertex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_mem_map_joinStageVertex_iff

#check TopComb.joinStageHomeomorph
/--
info: 'TopComb.joinStageHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinStageHomeomorph

#check TopComb.joinStageHomeomorph_val
/--
info: 'TopComb.joinStageHomeomorph_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinStageHomeomorph_val

#check TopComb.isClosed_joinStage
/--
info: 'TopComb.isClosed_joinStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_joinStage

#check TopComb.isClosed_iff_joinStage
/--
info: 'TopComb.isClosed_iff_joinStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_iff_joinStage

#check TopComb.continuous_iff_joinStage
/--
info: 'TopComb.continuous_iff_joinStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_iff_joinStage

#check TopComb.isConnBelow_joinStage
/--
info: 'TopComb.isConnBelow_joinStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_joinStage

#check TopComb.RelGCWComplex.exists_map_universalGSpace
/--
info: 'TopComb.RelGCWComplex.exists_map_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_map_universalGSpace

#check TopComb.RelGCWComplex.exists_map_joinStage
/--
info: 'TopComb.RelGCWComplex.exists_map_joinStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_map_joinStage

#check TopComb.continuousSMul_universalGSpace
/--
info: 'TopComb.continuousSMul_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_universalGSpace

#check TopComb.isNumerablePrincipal_universalGSpace
/--
info: 'TopComb.isNumerablePrincipal_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerablePrincipal_universalGSpace

#check TopComb.isUniversalPrincipal_universalGSpace
/--
info: 'TopComb.isUniversalPrincipal_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUniversalPrincipal_universalGSpace

#check TopComb.isNumerablePrincipal_iff_nonempty_map
/--
info: 'TopComb.isNumerablePrincipal_iff_nonempty_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerablePrincipal_iff_nonempty_map

#check TopComb.equivariantHomotopic_universalGSpace
/--
info: 'TopComb.equivariantHomotopic_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopic_universalGSpace

#check TopComb.homotopic_orbitMap_universalGSpace
/--
info: 'TopComb.homotopic_orbitMap_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_orbitMap_universalGSpace

#check TopComb.nonempty_equivariantHomotopyEquiv_of_contractible
/--
info: 'TopComb.nonempty_equivariantHomotopyEquiv_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomotopyEquiv_of_contractible

#check TopComb.RelGCWComplex.isNumerablePrincipal_of_free
/--
info: 'TopComb.RelGCWComplex.isNumerablePrincipal_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isNumerablePrincipal_of_free

#check TopComb.HasEquivariantCharts.classifyingSpaceProj_eq
/--
info: 'TopComb.HasEquivariantCharts.classifyingSpaceProj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.classifyingSpaceProj_eq

#check TopComb.HasEquivariantCharts.classifyingMap
/--
info: 'TopComb.HasEquivariantCharts.classifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.classifyingMap

#check TopComb.HasEquivariantCharts.classifyingMap_proj
/--
info: 'TopComb.HasEquivariantCharts.classifyingMap_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.classifyingMap_proj

#check TopComb.HasEquivariantCharts.eq_classifyingMap
/--
info: 'TopComb.HasEquivariantCharts.eq_classifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.eq_classifyingMap

#check TopComb.HasEquivariantCharts.homotopic_classifyingMap
/--
info: 'TopComb.HasEquivariantCharts.homotopic_classifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.homotopic_classifyingMap

#check TopComb.UniversalPullback
/--
info: 'TopComb.UniversalPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalPullback

#check TopComb.universalPullbackProj
/--
info: 'TopComb.universalPullbackProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.universalPullbackProj

#check TopComb.universalPullbackMap
/--
info: 'TopComb.universalPullbackMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.universalPullbackMap

#check TopComb.hasEquivariantCharts_classifyingSpaceProj
/--
info: 'TopComb.hasEquivariantCharts_classifyingSpaceProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_classifyingSpaceProj

#check TopComb.hasEquivariantCharts_universalPullback
/--
info: 'TopComb.hasEquivariantCharts_universalPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_universalPullback

#check TopComb.classifyingMap_universalPullback
/--
info: 'TopComb.classifyingMap_universalPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classifyingMap_universalPullback

#check TopComb.isNumerablePrincipal_universalPullback
/--
info: 'TopComb.isNumerablePrincipal_universalPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNumerablePrincipal_universalPullback

#check TopComb.HasEquivariantCharts.bundlesIso_classifyingMap
/--
info: 'TopComb.HasEquivariantCharts.bundlesIso_classifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.bundlesIso_classifyingMap

#check TopComb.HasEquivariantCharts.exists_bundlesIso_universalPullback
/--
info: 'TopComb.HasEquivariantCharts.exists_bundlesIso_universalPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_bundlesIso_universalPullback

#check TopComb.bundlesIso_universalPullback_iff
/--
info: 'TopComb.bundlesIso_universalPullback_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundlesIso_universalPullback_iff

#check TopComb.NumerablePrincipalBundle.nonempty_iso_iff
/--
info: 'TopComb.NumerablePrincipalBundle.nonempty_iso_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle.nonempty_iso_iff

#check TopComb.NumerablePrincipalBundle.ofCharts
/--
info: 'TopComb.NumerablePrincipalBundle.ofCharts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle.ofCharts

#check TopComb.NumerablePrincipalBundle.pullback
/--
info: 'TopComb.NumerablePrincipalBundle.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumerablePrincipalBundle.pullback

#check TopComb.PrincipalBundleClasses
/--
info: 'TopComb.PrincipalBundleClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalBundleClasses

#check TopComb.universalPullback
/--
info: 'TopComb.universalPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.universalPullback

#check TopComb.PrincipalBundleClasses.mk
/--
info: 'TopComb.PrincipalBundleClasses.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalBundleClasses.mk

#check TopComb.PrincipalBundleClasses.mk_eq_mk_iff
/--
info: 'TopComb.PrincipalBundleClasses.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalBundleClasses.mk_eq_mk_iff

#check TopComb.PrincipalBundleClasses.pullback
/--
info: 'TopComb.PrincipalBundleClasses.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalBundleClasses.pullback

#check TopComb.PrincipalBundleClasses.pullback_mk
/--
info: 'TopComb.PrincipalBundleClasses.pullback_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalBundleClasses.pullback_mk

#check TopComb.pullbackClass
/--
info: 'TopComb.pullbackClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackClass

#check TopComb.pullbackClass_mk
/--
info: 'TopComb.pullbackClass_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackClass_mk

#check TopComb.bijective_pullbackClass
/--
info: 'TopComb.bijective_pullbackClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pullbackClass

#check TopComb.pullbackClass_compLeft
/--
info: 'TopComb.pullbackClass_compLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackClass_compLeft

#check TopComb.paracompactSpace_of_cwComplex
/--
info: 'TopComb.paracompactSpace_of_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.paracompactSpace_of_cwComplex

#check TopComb.HasEquivariantCharts.exists_universalPullback_of_cwComplex
/--
info: 'TopComb.HasEquivariantCharts.exists_universalPullback_of_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEquivariantCharts.exists_universalPullback_of_cwComplex

#check TopComb.exists_smul_openCell_eq_of_smul_mem_skeletonLT
/--
info: 'TopComb.exists_smul_openCell_eq_of_smul_mem_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_openCell_eq_of_smul_mem_skeletonLT

#check IsFreeAction.eq_one_of_smul_openCell
/--
info: 'IsFreeAction.eq_one_of_smul_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsFreeAction.eq_one_of_smul_openCell

#check IsFreeAction.isCellularAction
/--
info: 'IsFreeAction.isCellularAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsFreeAction.isCellularAction

#check IsFreeAction.exists_map_universalGSpace_of_cwComplex
/--
info: 'IsFreeAction.exists_map_universalGSpace_of_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsFreeAction.exists_map_universalGSpace_of_cwComplex

#check IsFreeAction.exists_map_joinStage_of_cwComplex
/--
info: 'IsFreeAction.exists_map_joinStage_of_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsFreeAction.exists_map_joinStage_of_cwComplex

#check IsFreeAction.isNumerablePrincipal_of_cwComplex
/--
info: 'IsFreeAction.isNumerablePrincipal_of_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsFreeAction.isNumerablePrincipal_of_cwComplex

#check IsFreeAction.nonempty_equivariantHomotopyEquiv_of_cwComplex
/--
info: 'IsFreeAction.nonempty_equivariantHomotopyEquiv_of_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsFreeAction.nonempty_equivariantHomotopyEquiv_of_cwComplex

#check EquivariantMap.exists_nhds_disjoint
/--
info: 'EquivariantMap.exists_nhds_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.exists_nhds_disjoint

#check TopComb.ratTranslation
/--
info: 'TopComb.ratTranslation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ratTranslation

#check TopComb.isEmpty_equivariantMap_real_universalGSpace
/--
info: 'TopComb.isEmpty_equivariantMap_real_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_equivariantMap_real_universalGSpace
