module

import TopComb.Smith.VertexOrder
import TopComb.Smith.Cochains
import TopComb.Smith.EdgeCondition
import TopComb.Smith.FreeCyclic
import TopComb.Smith.TransferTower
import TopComb.Smith.Explicit
import TopComb.Smith.QuotientSphere

/-!
# Axiom audit for simplicial cohomology and further Smith theory

Vertex-order independence (`Smith/VertexOrder.lean`), simplicial cochains and the cohomology Smith
sequence (`Smith/Cochains.lean`), the edge condition (`Smith/EdgeCondition.lean`), free cyclic
actions (`Smith/FreeCyclic.lean`), transfers in a tower (`Smith/TransferTower.lean`), the explicit
isomorphism (5.3) (`Smith/Explicit.lean`) and orbit spaces of homology spheres
(`Smith/QuotientSphere.lean`), for Bredon's *Introduction to Compact Transformation Groups*. Every
guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.relChainComplexOrderIso

/--
info: 'TopComb.Smith.relChainComplexOrderIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexOrderIso

#check @TopComb.Smith.relHomologyOrderIso

/--
info: 'TopComb.Smith.relHomologyOrderIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relHomologyOrderIso

#check @TopComb.Smith.relHomologyOrderIso_hom

/--
info: 'TopComb.Smith.relHomologyOrderIso_hom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relHomologyOrderIso_hom

#check @TopComb.Smith.nonempty_relHomology_linearEquiv_of_order

/--
info: 'TopComb.Smith.nonempty_relHomology_linearEquiv_of_order' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.nonempty_relHomology_linearEquiv_of_order

#check @TopComb.Smith.cochainMap

/--
info: 'TopComb.Smith.cochainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainMap

#check @TopComb.Smith.cohomologyMap

/--
info: 'TopComb.Smith.cohomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap

#check @TopComb.Smith.cochainMap_comp

/--
info: 'TopComb.Smith.cochainMap_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainMap_comp

#check @TopComb.Smith.cochainMap_id

/--
info: 'TopComb.Smith.cochainMap_id' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainMap_id

#check @TopComb.Smith.cochainMap_zero

/--
info: 'TopComb.Smith.cochainMap_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainMap_zero

#check @TopComb.Smith.cochainMap_add

/--
info: 'TopComb.Smith.cochainMap_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainMap_add

#check @TopComb.Smith.cochainMap_sum

/--
info: 'TopComb.Smith.cochainMap_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainMap_sum

#check @TopComb.Smith.cochainMap_nsmul

/--
info: 'TopComb.Smith.cochainMap_nsmul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainMap_nsmul

#check @TopComb.Smith.cohomologyMap_comp

/--
info: 'TopComb.Smith.cohomologyMap_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_comp

#check @TopComb.Smith.cohomologyMap_id

/--
info: 'TopComb.Smith.cohomologyMap_id' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_id

#check @TopComb.Smith.cohomologyMap_sum

/--
info: 'TopComb.Smith.cohomologyMap_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_sum

#check @TopComb.Smith.cohomologyMap_nsmul

/--
info: 'TopComb.Smith.cohomologyMap_nsmul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_nsmul

#check @TopComb.Smith.cohomologyMap_comp_apply

/--
info: 'TopComb.Smith.cohomologyMap_comp_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_comp_apply

#check @TopComb.Smith.cohomologyIsoOfIso

/--
info: 'TopComb.Smith.cohomologyIsoOfIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyIsoOfIso

#check @TopComb.Smith.cohomologyIsoOfIso_hom

/--
info: 'TopComb.Smith.cohomologyIsoOfIso_hom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyIsoOfIso_hom

#check @TopComb.Smith.homologyEquivProdOfBiprod

/--
info: 'TopComb.Smith.homologyEquivProdOfBiprod' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEquivProdOfBiprod

#check @TopComb.Smith.homologyEquivProdOfBiprod_apply

/--
info: 'TopComb.Smith.homologyEquivProdOfBiprod_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEquivProdOfBiprod_apply

#check @TopComb.Smith.isSplitMono_of_mono_moduleCat

/--
info: 'TopComb.Smith.isSplitMono_of_mono_moduleCat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isSplitMono_of_mono_moduleCat

#check @TopComb.Smith.relCochainComplex

/--
info: 'TopComb.Smith.relCochainComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relCochainComplex

#check @TopComb.Smith.relCohomology

/--
info: 'TopComb.Smith.relCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relCohomology

#check @TopComb.Smith.smithCochainComplex

/--
info: 'TopComb.Smith.smithCochainComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCochainComplex

#check @TopComb.Smith.smithCohomology

/--
info: 'TopComb.Smith.smithCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomology

#check @TopComb.Smith.fixedCohomology

/--
info: 'TopComb.Smith.fixedCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedCohomology

#check @TopComb.Smith.smithCohomologyProjection

/--
info: 'TopComb.Smith.smithCohomologyProjection' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyProjection

#check @TopComb.Smith.smithCohomologyInclusion

/--
info: 'TopComb.Smith.smithCohomologyInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyInclusion

#check @TopComb.Smith.smithSumCohomologyEquiv

/--
info: 'TopComb.Smith.smithSumCohomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSumCohomologyEquiv

#check @TopComb.Smith.smithCohomologyInclusion_eq

/--
info: 'TopComb.Smith.smithCohomologyInclusion_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyInclusion_eq

#check @TopComb.Smith.isSplitMono_smithShortComplex_f

/--
info: 'TopComb.Smith.isSplitMono_smithShortComplex_f' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isSplitMono_smithShortComplex_f

#check @TopComb.Smith.smithCochainShortExact

/--
info: 'TopComb.Smith.smithCochainShortExact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCochainShortExact

#check @TopComb.Smith.smithCohomologyConnecting

/--
info: 'TopComb.Smith.smithCohomologyConnecting' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyConnecting

#check @TopComb.Smith.exact_smithCohomologyProjection_inclusion

/--
info: 'TopComb.Smith.exact_smithCohomologyProjection_inclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_smithCohomologyProjection_inclusion

#check @TopComb.Smith.exact_smithCohomologyInclusion_connecting

/--
info: 'TopComb.Smith.exact_smithCohomologyInclusion_connecting' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_smithCohomologyInclusion_connecting

#check @TopComb.Smith.exact_smithCohomologyConnecting_projection

/--
info: 'TopComb.Smith.exact_smithCohomologyConnecting_projection' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_smithCohomologyConnecting_projection

#check @TopComb.Smith.smithCohomologySigmaIso

/--
info: 'TopComb.Smith.smithCohomologySigmaIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologySigmaIso

#check @TopComb.Smith.relChainComplexSmul_comp_quotientChainComplexMap

/--
info: 'TopComb.Smith.relChainComplexSmul_comp_quotientChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexSmul_comp_quotientChainComplexMap

#check @TopComb.Smith.cohomologyRep

/--
info: 'TopComb.Smith.cohomologyRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyRep

#check @TopComb.Smith.cohomologyRep_apply

/--
info: 'TopComb.Smith.cohomologyRep_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyRep_apply

#check @TopComb.Smith.mem_cohomologyRep_invariants_iff

/--
info: 'TopComb.Smith.mem_cohomologyRep_invariants_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_cohomologyRep_invariants_iff

#check @TopComb.Smith.quotientCohomologyMap_mem_invariants

/--
info: 'TopComb.Smith.quotientCohomologyMap_mem_invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientCohomologyMap_mem_invariants

#check @TopComb.Smith.transferCohomology

/--
info: 'TopComb.Smith.transferCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferCohomology

#check @TopComb.Smith.quotientCohomologyMap_comp_transferCohomology

/--
info: 'TopComb.Smith.quotientCohomologyMap_comp_transferCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientCohomologyMap_comp_transferCohomology

#check @TopComb.Smith.transferCohomology_comp_quotientCohomologyMap

/--
info: 'TopComb.Smith.transferCohomology_comp_quotientCohomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferCohomology_comp_quotientCohomologyMap

#check @TopComb.Smith.transferCohomology_comp_quotientCohomologyMap_eq_norm

/--
info: 'TopComb.Smith.transferCohomology_comp_quotientCohomologyMap_eq_norm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferCohomology_comp_quotientCohomologyMap_eq_norm

#check @TopComb.Smith.transferCohomology_quotientCohomologyMap

/--
info: 'TopComb.Smith.transferCohomology_quotientCohomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferCohomology_quotientCohomologyMap

#check @TopComb.Smith.quotientCohomologyMap_transferCohomology_of_mem_invariants

/--
info: 'TopComb.Smith.quotientCohomologyMap_transferCohomology_of_mem_invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientCohomologyMap_transferCohomology_of_mem_invariants

#check @TopComb.Smith.bijective_quotientCohomologyMap_invariants

/--
info: 'TopComb.Smith.bijective_quotientCohomologyMap_invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_quotientCohomologyMap_invariants

#check @TopComb.Smith.bijective_transferCohomology_invariants

/--
info: 'TopComb.Smith.bijective_transferCohomology_invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_transferCohomology_invariants

#check @TopComb.Smith.injective_quotientCohomologyMap

/--
info: 'TopComb.Smith.injective_quotientCohomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_quotientCohomologyMap

#check @TopComb.Smith.ker_transferCohomology_eq_ker_normCohomologyMap

/--
info: 'TopComb.Smith.ker_transferCohomology_eq_ker_normCohomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_transferCohomology_eq_ker_normCohomologyMap

#check @TopComb.Smith.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology

/--
info: 'TopComb.Smith.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology

#check @TopComb.Smith.EdgeCondition

/--
info: 'TopComb.Smith.EdgeCondition' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.EdgeCondition

#check @TopComb.Smith.isRegularAction_of_edgeCondition

/--
info: 'TopComb.Smith.isRegularAction_of_edgeCondition' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isRegularAction_of_edgeCondition

#check @TopComb.Smith.edgeCondition_barycentricSubdivision

/--
info: 'TopComb.Smith.edgeCondition_barycentricSubdivision' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.edgeCondition_barycentricSubdivision

#check @TopComb.Smith.edgeCondition_sd_sd

/--
info: 'TopComb.Smith.edgeCondition_sd_sd' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.edgeCondition_sd_sd

#check @TopComb.Smith.edgeExampleAction

/--
info: 'TopComb.Smith.edgeExampleAction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.edgeExampleAction

#check @TopComb.Smith.edgeExampleComplex

/--
info: 'TopComb.Smith.edgeExampleComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.edgeExampleComplex

#check @TopComb.Smith.mem_edgeExampleComplex

/--
info: 'TopComb.Smith.mem_edgeExampleComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_edgeExampleComplex

#check @TopComb.Smith.exists_isRegularAction_not_edgeCondition

/--
info: 'TopComb.Smith.exists_isRegularAction_not_edgeCondition' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_isRegularAction_not_edgeCondition

#check @TopComb.Smith.normElt

/--
info: 'TopComb.Smith.normElt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.normElt

#check @TopComb.Smith.mul_normElt

/--
info: 'TopComb.Smith.mul_normElt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mul_normElt

#check @TopComb.Smith.normElt_mul

/--
info: 'TopComb.Smith.normElt_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.normElt_mul

#check @TopComb.Smith.one_sub_mul_normElt

/--
info: 'TopComb.Smith.one_sub_mul_normElt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.one_sub_mul_normElt

#check @TopComb.Smith.normElt_mul_one_sub

/--
info: 'TopComb.Smith.normElt_mul_one_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.normElt_mul_one_sub

#check @TopComb.Smith.sum_range_orderOf_pow

/--
info: 'TopComb.Smith.sum_range_orderOf_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sum_range_orderOf_pow

#check @TopComb.Smith.conjSum

/--
info: 'TopComb.Smith.conjSum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.conjSum

#check @TopComb.Smith.contractionElt

/--
info: 'TopComb.Smith.contractionElt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.contractionElt

#check @TopComb.Smith.one_sub_mul_contractionElt

/--
info: 'TopComb.Smith.one_sub_mul_contractionElt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.one_sub_mul_contractionElt

#check @TopComb.Smith.lmapDomain_smul_apply

/--
info: 'TopComb.Smith.lmapDomain_smul_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.lmapDomain_smul_apply

#check @TopComb.Smith.permHom

/--
info: 'TopComb.Smith.permHom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.permHom

#check @TopComb.Smith.permHom_single

/--
info: 'TopComb.Smith.permHom_single' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.permHom_single

#check @TopComb.Smith.permHom_apply

/--
info: 'TopComb.Smith.permHom_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.permHom_apply

#check @TopComb.Smith.permNorm

/--
info: 'TopComb.Smith.permNorm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.permNorm

#check @TopComb.Smith.orbitRep

/--
info: 'TopComb.Smith.orbitRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.orbitRep

#check @TopComb.Smith.exists_smul_eq_orbitRep

/--
info: 'TopComb.Smith.exists_smul_eq_orbitRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_smul_eq_orbitRep

#check @TopComb.Smith.orbitRep_smul

/--
info: 'TopComb.Smith.orbitRep_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.orbitRep_smul

#check @TopComb.Smith.repEnd

/--
info: 'TopComb.Smith.repEnd' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.repEnd

#check @TopComb.Smith.repEnd_apply

/--
info: 'TopComb.Smith.repEnd_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.repEnd_apply

#check @TopComb.Smith.sum_permHom_repEnd_permHom_inv

/--
info: 'TopComb.Smith.sum_permHom_repEnd_permHom_inv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sum_permHom_repEnd_permHom_inv

#check @TopComb.Smith.ker_one_sub_permHom_eq_range

/--
info: 'TopComb.Smith.ker_one_sub_permHom_eq_range' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_one_sub_permHom_eq_range

#check @TopComb.Smith.ker_normElt_eq_range

/--
info: 'TopComb.Smith.ker_normElt_eq_range' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_normElt_eq_range

#check @TopComb.Smith.chainRep_eq_permHom

/--
info: 'TopComb.Smith.chainRep_eq_permHom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.chainRep_eq_permHom

#check @TopComb.Smith.normMap_eq_normElt

/--
info: 'TopComb.Smith.normMap_eq_normElt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.normMap_eq_normElt

#check @TopComb.Smith.shortExact_range_iff

/--
info: 'TopComb.Smith.shortExact_range_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.shortExact_range_iff

#check @TopComb.Smith.smithSequence_exact_of_free

/--
info: 'TopComb.Smith.smithSequence_exact_of_free' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSequence_exact_of_free

#check @TopComb.Smith.smul_eq_one_of_fixed_le

/--
info: 'TopComb.Smith.smul_eq_one_of_fixed_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smul_eq_one_of_fixed_le

#check @TopComb.Smith.smithSequence_exact_of_fixed_le

/--
info: 'TopComb.Smith.smithSequence_exact_of_fixed_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSequence_exact_of_fixed_le

#check @TopComb.Smith.normMap_eq_sum_rightCoset

/--
info: 'TopComb.Smith.normMap_eq_sum_rightCoset' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.normMap_eq_sum_rightCoset

#check @TopComb.Smith.transferChainMap_comp_subgroupTransferChainMap

/--
info: 'TopComb.Smith.transferChainMap_comp_subgroupTransferChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferChainMap_comp_subgroupTransferChainMap

#check @TopComb.Smith.subgroupTransferChainComplexMap_comp_transferChainComplexMap

/--
info: 'TopComb.Smith.subgroupTransferChainComplexMap_comp_transferChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransferChainComplexMap_comp_transferChainComplexMap

#check @TopComb.Smith.subgroupTransfer_comp_transfer

/--
info: 'TopComb.Smith.subgroupTransfer_comp_transfer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransfer_comp_transfer

#check @TopComb.Smith.transferCohomology_comp_subgroupTransferCohomology

/--
info: 'TopComb.Smith.transferCohomology_comp_subgroupTransferCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferCohomology_comp_subgroupTransferCohomology

#check @TopComb.Smith.transferChainComplexMap_tower

/--
info: 'TopComb.Smith.transferChainComplexMap_tower' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferChainComplexMap_tower

#check @TopComb.Smith.tsum_Ici_ite_eq

/--
info: 'TopComb.Smith.tsum_Ici_ite_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tsum_Ici_ite_eq

#check @TopComb.Smith.IsModHomologyDisk.subsingleton

/--
info: 'TopComb.Smith.IsModHomologyDisk.subsingleton' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologyDisk.subsingleton

#check @TopComb.Smith.IsModHomologyDisk.rankENat_self

/--
info: 'TopComb.Smith.IsModHomologyDisk.rankENat_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologyDisk.rankENat_self

#check @TopComb.Smith.IsModHomologyDisk.tsum_Ici

/--
info: 'TopComb.Smith.IsModHomologyDisk.tsum_Ici' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologyDisk.tsum_Ici

#check @TopComb.Smith.IsModHomologyDisk.finiteDimensional

/--
info: 'TopComb.Smith.IsModHomologyDisk.finiteDimensional' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologyDisk.finiteDimensional

#check @TopComb.Smith.IsModHomologyDisk.finrank_self

/--
info: 'TopComb.Smith.IsModHomologyDisk.finrank_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologyDisk.finrank_self

#check @TopComb.Smith.bijective_fst_of_subsingleton

/--
info: 'TopComb.Smith.bijective_fst_of_subsingleton' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_fst_of_subsingleton

#check @TopComb.Smith.bijective_snd_of_subsingleton

/--
info: 'TopComb.Smith.bijective_snd_of_subsingleton' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_snd_of_subsingleton

#check @TopComb.Smith.subsingleton_smithHomology_of_lt

/--
info: 'TopComb.Smith.subsingleton_smithHomology_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_smithHomology_of_lt

#check @TopComb.Smith.le_of_isModHomologyDisk_fixed

/--
info: 'TopComb.Smith.le_of_isModHomologyDisk_fixed' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.le_of_isModHomologyDisk_fixed

#check @TopComb.Smith.homologyMap_relChainComplexSmul_top

/--
info: 'TopComb.Smith.homologyMap_relChainComplexSmul_top' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_relChainComplexSmul_top

#check @TopComb.Smith.injective_smithInclusion_top

/--
info: 'TopComb.Smith.injective_smithInclusion_top' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_smithInclusion_top

#check @TopComb.Smith.smithProjection_top_eq_zero

/--
info: 'TopComb.Smith.smithProjection_top_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithProjection_top_eq_zero

#check @TopComb.Smith.bijective_smithConnecting_disk

/--
info: 'TopComb.Smith.bijective_smithConnecting_disk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_smithConnecting_disk

#check @TopComb.Smith.bijective_fixedInclusion_top

/--
info: 'TopComb.Smith.bijective_fixedInclusion_top' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_fixedInclusion_top

#check @TopComb.Smith.bijective_smithInclusion_top

/--
info: 'TopComb.Smith.bijective_smithInclusion_top' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_smithInclusion_top

#check @TopComb.Smith.subsingleton_smithHomology_fixedDegree

/--
info: 'TopComb.Smith.subsingleton_smithHomology_fixedDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_smithHomology_fixedDegree

#check @TopComb.Smith.bijective_fst_smithConnecting_disk

/--
info: 'TopComb.Smith.bijective_fst_smithConnecting_disk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_fst_smithConnecting_disk

#check @TopComb.Smith.bijective_snd_smithConnecting_disk

/--
info: 'TopComb.Smith.bijective_snd_smithConnecting_disk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_snd_smithConnecting_disk

#check @TopComb.Smith.smithDiskChainEquiv

/--
info: 'TopComb.Smith.smithDiskChainEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithDiskChainEquiv

#check @TopComb.Smith.smithDiskEquiv

/--
info: 'TopComb.Smith.smithDiskEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithDiskEquiv

#check @TopComb.Smith.injective_of_exact_of_subsingleton

/--
info: 'TopComb.Smith.injective_of_exact_of_subsingleton' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_of_exact_of_subsingleton

#check @TopComb.Smith.surjective_of_exact_of_subsingleton

/--
info: 'TopComb.Smith.surjective_of_exact_of_subsingleton' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_of_exact_of_subsingleton

#check @TopComb.Smith.subsingleton_of_exact

/--
info: 'TopComb.Smith.subsingleton_of_exact' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_of_exact

#check @TopComb.Smith.injective_of_exact_of_rankENat

/--
info: 'TopComb.Smith.injective_of_exact_of_rankENat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_of_exact_of_rankENat

#check @TopComb.Smith.IsModHomologySphere.subsingleton

/--
info: 'TopComb.Smith.IsModHomologySphere.subsingleton' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologySphere.subsingleton

#check @TopComb.Smith.IsModHomologySphere.rankENat_eq_one

/--
info: 'TopComb.Smith.IsModHomologySphere.rankENat_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologySphere.rankENat_eq_one

#check @TopComb.Smith.IsModHomologySphere.tsum_Ici

/--
info: 'TopComb.Smith.IsModHomologySphere.tsum_Ici' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologySphere.tsum_Ici

#check @TopComb.Smith.IsModHomologySphere.finiteDimensional

/--
info: 'TopComb.Smith.IsModHomologySphere.finiteDimensional' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModHomologySphere.finiteDimensional

#check @TopComb.Smith.subsingleton_smithHomology_sphere_of_lt

/--
info: 'TopComb.Smith.subsingleton_smithHomology_sphere_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_smithHomology_sphere_of_lt

#check @TopComb.Smith.subsingleton_smithHomology_sphere_of_le

/--
info: 'TopComb.Smith.subsingleton_smithHomology_sphere_of_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_smithHomology_sphere_of_le

#check @TopComb.Smith.injective_smithInclusion_sphere_top

/--
info: 'TopComb.Smith.injective_smithInclusion_sphere_top' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_smithInclusion_sphere_top

#check @TopComb.Smith.homologyMap_relChainComplexSmul_sphere

/--
info: 'TopComb.Smith.homologyMap_relChainComplexSmul_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_relChainComplexSmul_sphere

#check @TopComb.Smith.smithProjection_sphere_top_eq_zero

/--
info: 'TopComb.Smith.smithProjection_sphere_top_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithProjection_sphere_top_eq_zero

#check @TopComb.Smith.bijective_smithConnecting_sphere

/--
info: 'TopComb.Smith.bijective_smithConnecting_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_smithConnecting_sphere

#check @TopComb.Smith.bijective_smithInclusion_sphere_top

/--
info: 'TopComb.Smith.bijective_smithInclusion_sphere_top' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_smithInclusion_sphere_top

#check @TopComb.Smith.rankENat_smithHomology_sphere_eq_one

/--
info: 'TopComb.Smith.rankENat_smithHomology_sphere_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_smithHomology_sphere_eq_one

#check @TopComb.Smith.rankENat_smithHomology_sphere_zero_of_isEmpty

/--
info: 'TopComb.Smith.rankENat_smithHomology_sphere_zero_of_isEmpty' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_smithHomology_sphere_zero_of_isEmpty

#check @TopComb.Smith.rankENat_smithHomology_sphere

/--
info: 'TopComb.Smith.rankENat_smithHomology_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_smithHomology_sphere

#check @TopComb.Smith.rankENat_smithHomology_sphere_of_isEmpty

/--
info: 'TopComb.Smith.rankENat_smithHomology_sphere_of_isEmpty' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_smithHomology_sphere_of_isEmpty

#check @TopComb.Smith.rankENat_smithHomology_sigma_zero_of_isEmpty

/--
info: 'TopComb.Smith.rankENat_smithHomology_sigma_zero_of_isEmpty' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_smithHomology_sigma_zero_of_isEmpty

#check @TopComb.Smith.fixedSupSubcomplex_bot_of_isEmpty

/--
info: 'TopComb.Smith.fixedSupSubcomplex_bot_of_isEmpty' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedSupSubcomplex_bot_of_isEmpty

#check @TopComb.Smith.rankENat_quotient_homology_of_isEmpty

/--
info: 'TopComb.Smith.rankENat_quotient_homology_of_isEmpty' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_quotient_homology_of_isEmpty

#check @TopComb.Smith.rankENat_quotient_homology_of_sphere

/--
info: 'TopComb.Smith.rankENat_quotient_homology_of_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_quotient_homology_of_sphere
