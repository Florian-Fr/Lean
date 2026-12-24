module

import TopComb.Cohomology.DoubleCover.SimplicialComplexFormula
import TopComb.Covering.CharacteristicClass

/-! Characteristic classes of principal bundles of discrete groups, and the simplicial formula for
the powers of the first Stiefel–Whitney class of a double cover. -/

#check TopComb.Height.DoubleCover.pull_eq_zero_iff
/--
info: 'TopComb.Height.DoubleCover.pull_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.pull_eq_zero_iff

#check TopComb.Height.DoubleCover.eq_w₁_iff_ne_zero
/--
info: 'TopComb.Height.DoubleCover.eq_w₁_iff_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.eq_w₁_iff_ne_zero

#check TopComb.Height.DoubleCover.eq_w₁_iff_ne_zero_of_contractibleSpace
/--
info: 'TopComb.Height.DoubleCover.eq_w₁_iff_ne_zero_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.eq_w₁_iff_ne_zero_of_contractibleSpace

#check TopComb.singularCohomologyMap_eq_of_homotopic
/--
info: 'TopComb.singularCohomologyMap_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_eq_of_homotopic

#check TopComb.someClassifyingMap
/--
info: 'TopComb.someClassifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.someClassifyingMap

#check TopComb.characteristicClass
/--
info: 'TopComb.characteristicClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characteristicClass

#check TopComb.characteristicClass_eq_of_map
/--
info: 'TopComb.characteristicClass_eq_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characteristicClass_eq_of_map

#check TopComb.map_characteristicClass
/--
info: 'TopComb.map_characteristicClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_characteristicClass

#check TopComb.BundlesIso.characteristicClass_eq
/--
info: 'TopComb.BundlesIso.characteristicClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundlesIso.characteristicClass_eq

#check TopComb.characteristicClass_universalPullback
/--
info: 'TopComb.characteristicClass_universalPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characteristicClass_universalPullback

#check TopComb.characteristicClass_eq_of_bundlesIso
/--
info: 'TopComb.characteristicClass_eq_of_bundlesIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characteristicClass_eq_of_bundlesIso

#check TopComb.characteristicClass_classifyingSpaceProj
/--
info: 'TopComb.characteristicClass_classifyingSpaceProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characteristicClass_classifyingSpaceProj

#check TopComb.isQuotientCoveringMap_universalDoubleCover
/--
info: 'TopComb.isQuotientCoveringMap_universalDoubleCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientCoveringMap_universalDoubleCover

#check TopComb.eq_w₁_universalDoubleCover_iff
/--
info: 'TopComb.eq_w₁_universalDoubleCover_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_w₁_universalDoubleCover_iff

#check TopComb.characteristicClass_eq_w₁
/--
info: 'TopComb.characteristicClass_eq_w₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characteristicClass_eq_w₁

#check TopComb.GluingData.shortComplexHomologyIso_homologyπ
/--
info: 'TopComb.GluingData.shortComplexHomologyIso_homologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.shortComplexHomologyIso_homologyπ

#check TopComb.GluingData.cocycleClass
/--
info: 'TopComb.GluingData.cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cocycleClass

#check TopComb.GluingData.cohomologyCochainsIso_homologyπ
/--
info: 'TopComb.GluingData.cohomologyCochainsIso_homologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cohomologyCochainsIso_homologyπ

#check TopComb.GluingData.homCochains
/--
info: 'TopComb.GluingData.homCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.homCochains

#check TopComb.GluingData.cohomologyIso_homologyπ
/--
info: 'TopComb.GluingData.cohomologyIso_homologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cohomologyIso_homologyπ

#check TopComb.GluingData.values_homChainsToSSet
/--
info: 'TopComb.GluingData.values_homChainsToSSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.values_homChainsToSSet

#check TopComb.GluingData.values_homChainsToSSet_of_degenerate
/--
info: 'TopComb.GluingData.values_homChainsToSSet_of_degenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.values_homChainsToSSet_of_degenerate

#check TopComb.GluingData.homCochainsSSet
/--
info: 'TopComb.GluingData.homCochainsSSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.homCochainsSSet

#check TopComb.GluingData.cocycleValues
/--
info: 'TopComb.GluingData.cocycleValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cocycleValues

#check TopComb.GluingData.homChainsToSSet_symm
/--
info: 'TopComb.GluingData.homChainsToSSet_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.homChainsToSSet_symm

#check TopComb.GluingData.cocycleValues_mem_cocycles
/--
info: 'TopComb.GluingData.cocycleValues_mem_cocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cocycleValues_mem_cocycles

#check TopComb.GluingData.cohomologyIsoSSet_cocycleClass
/--
info: 'TopComb.GluingData.cohomologyIsoSSet_cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cohomologyIsoSSet_cocycleClass

#check TopComb.GluingData.singularCohomologyIsoSSet_cocycleClass
/--
info: 'TopComb.GluingData.singularCohomologyIsoSSet_cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.singularCohomologyIsoSSet_cocycleClass

#check TopComb.GluingData.unit_comp_fromRealization
/--
info: 'TopComb.GluingData.unit_comp_fromRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.unit_comp_fromRealization

#check TopComb.GluingData.cohomologyIsoSingular_cocycleClass
/--
info: 'TopComb.GluingData.cohomologyIsoSingular_cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cohomologyIsoSingular_cocycleClass

#check TopComb.GluingData.spaceMap_id
/--
info: 'TopComb.GluingData.spaceMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.spaceMap_id

#check TopComb.GluingData.spaceMap_comp
/--
info: 'TopComb.GluingData.spaceMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.spaceMap_comp

#check TopComb.GluingData.spaceMulAction
/--
info: 'TopComb.GluingData.spaceMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.spaceMulAction

#check TopComb.GluingData.smul_point
/--
info: 'TopComb.GluingData.smul_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.smul_point

#check TopComb.GluingData.orbitSpaceMap
/--
info: 'TopComb.GluingData.orbitSpaceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitSpaceMap

#check TopComb.GluingData.orbitSpaceMap_point
/--
info: 'TopComb.GluingData.orbitSpaceMap_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitSpaceMap_point

#check TopComb.GluingData.orbitGluingSpaceHomeomorph_orbitSpaceMap
/--
info: 'TopComb.GluingData.orbitGluingSpaceHomeomorph_orbitSpaceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitGluingSpaceHomeomorph_orbitSpaceMap

#check TopComb.GluingData.orbitSpaceMap_eq_iff
/--
info: 'TopComb.GluingData.orbitSpaceMap_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitSpaceMap_eq_iff

#check TopComb.GluingData.isQuotientMap_orbitSpaceMap
/--
info: 'TopComb.GluingData.isQuotientMap_orbitSpaceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isQuotientMap_orbitSpaceMap

#check TopComb.GluingData.isFreeAction_space
/--
info: 'TopComb.GluingData.isFreeAction_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isFreeAction_space

#check TopComb.GluingData.t2Space_space
/--
info: 'TopComb.GluingData.t2Space_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.t2Space_space

#check TopComb.GluingData.isQuotientCoveringMap
/--
info: 'TopComb.GluingData.isQuotientCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isQuotientCoveringMap

#check TopComb.consecutive_eq_ite
/--
info: 'TopComb.consecutive_eq_ite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consecutive_eq_ite

#check TopComb.cycleValue_cupCycles_of_eq
/--
info: 'TopComb.cycleValue_cupCycles_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cycleValue_cupCycles_of_eq

#check TopComb.app_σ
/--
info: 'TopComb.app_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.app_σ

#check TopComb.consecutive_vertexAt_σ
/--
info: 'TopComb.consecutive_vertexAt_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consecutive_vertexAt_σ

#check TopComb.GluingData.IsTransversal
/--
info: 'TopComb.GluingData.IsTransversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsTransversal

#check TopComb.GluingData.IsMulticoloured
/--
info: 'TopComb.GluingData.IsMulticoloured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsMulticoloured

#check TopComb.GluingData.IsTransversal.eq_one
/--
info: 'TopComb.GluingData.IsTransversal.eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsTransversal.eq_one

#check TopComb.GluingData.exists_isTransversal
/--
info: 'TopComb.GluingData.exists_isTransversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.exists_isTransversal

#check TopComb.GluingData.IsTransversal.isMulticoloured_app_iff
/--
info: 'TopComb.GluingData.IsTransversal.isMulticoloured_app_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsTransversal.isMulticoloured_app_iff

#check TopComb.GluingData.IsMulticolouredOrbit
/--
info: 'TopComb.GluingData.IsMulticolouredOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsMulticolouredOrbit

#check TopComb.GluingData.IsTransversal.isMulticolouredOrbit_iff
/--
info: 'TopComb.GluingData.IsTransversal.isMulticolouredOrbit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsTransversal.isMulticolouredOrbit_iff

#check TopComb.GluingData.multicolouredCochain
/--
info: 'TopComb.GluingData.multicolouredCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.multicolouredCochain

#check TopComb.GluingData.multicolouredCochain_eq_sum
/--
info: 'TopComb.GluingData.multicolouredCochain_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.multicolouredCochain_eq_sum

#check TopComb.GluingData.orbitCochain
/--
info: 'TopComb.GluingData.orbitCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitCochain

#check TopComb.GluingData.orbitCochain_app
/--
info: 'TopComb.GluingData.orbitCochain_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitCochain_app

#check TopComb.GluingData.multicolouredCochain_eq_sum_representatives
/--
info: 'TopComb.GluingData.multicolouredCochain_eq_sum_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.multicolouredCochain_eq_sum_representatives

#check TopComb.GluingData.IsTransversal.exists_label
/--
info: 'TopComb.GluingData.IsTransversal.exists_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsTransversal.exists_label

#check TopComb.GluingData.singMap_orbitSpaceMap
/--
info: 'TopComb.GluingData.singMap_orbitSpaceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.singMap_orbitSpaceMap

#check TopComb.GluingData.vertexAt_desc_toSingular
/--
info: 'TopComb.GluingData.vertexAt_desc_toSingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.vertexAt_desc_toSingular

#check TopComb.GluingData.class_of_lifts
/--
info: 'TopComb.GluingData.class_of_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.class_of_lifts

#check TopComb.GluingData.class_multicolouredCochain
/--
info: 'TopComb.GluingData.class_multicolouredCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.class_multicolouredCochain

#check TopComb.exists_orderedComplex_of_conditionA'
/--
info: 'TopComb.exists_orderedComplex_of_conditionA'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orderedComplex_of_conditionA'

#check TopComb.orderedAction
/--
info: 'TopComb.orderedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedAction

#check TopComb.orderedVertex_orderedAction
/--
info: 'TopComb.orderedVertex_orderedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedVertex_orderedAction

#check TopComb.orderedSpaceMap_smul
/--
info: 'TopComb.orderedSpaceMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedSpaceMap_smul

#check TopComb.exists_transversal_of_involution
/--
info: 'TopComb.exists_transversal_of_involution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transversal_of_involution

#check TopComb.isQuotientCoveringMap_realization
/--
info: 'TopComb.isQuotientCoveringMap_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientCoveringMap_realization

#check TopComb.conditionA'_of_free_realization
/--
info: 'TopComb.conditionA'_of_free_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conditionA'_of_free_realization

#check TopComb.orderedVertexSet
/--
info: 'TopComb.orderedVertexSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedVertexSet

#check TopComb.isMulticoloured_orderedVertexSet_iff
/--
info: 'TopComb.isMulticoloured_orderedVertexSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMulticoloured_orderedVertexSet_iff

#check TopComb.isTransversal_orderedVertexSet
/--
info: 'TopComb.isTransversal_orderedVertexSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransversal_orderedVertexSet

#check TopComb.exists_class_multicolouredCochain
/--
info: 'TopComb.exists_class_multicolouredCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_class_multicolouredCochain
