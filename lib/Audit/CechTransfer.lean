module

import TopComb.Cech.SubgroupTransfer

/-! # Axiom audit of the library: the transfer in Čech cohomology

Prints the statements on the transfer of finite group actions in Čech cohomology (Section III.7
of Bredon's *Introduction to Compact Transformation Groups*: (7.1), Theorem III.7.2 in
cohomology, and the transfer of a subgroup) together with the naturality of the simplicial
transfers, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechTransfer.lean`. -/

#check TopComb.Smith.transferChainComplexMap_naturality
/-- info: 'TopComb.Smith.transferChainComplexMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferChainComplexMap_naturality

#check TopComb.Smith.transferCohomology_naturality
/-- info: 'TopComb.Smith.transferCohomology_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferCohomology_naturality

#check TopComb.Smith.transferCohomology_naturality_of_areContiguous
/-- info: 'TopComb.Smith.transferCohomology_naturality_of_areContiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferCohomology_naturality_of_areContiguous

#check TopComb.Smith.subgroup_equivariant
/-- info: 'TopComb.Smith.subgroup_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroup_equivariant

#check TopComb.Smith.rightCosetSumMap_naturality
/-- info: 'TopComb.Smith.rightCosetSumMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rightCosetSumMap_naturality

#check TopComb.Smith.subgroupTransferChainMap_naturality
/-- info: 'TopComb.Smith.subgroupTransferChainMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransferChainMap_naturality

#check TopComb.Smith.subgroupTransferChainComplexMap_naturality
/-- info: 'TopComb.Smith.subgroupTransferChainComplexMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransferChainComplexMap_naturality

#check TopComb.Smith.subgroupTransferCohomology_naturality
/-- info: 'TopComb.Smith.subgroupTransferCohomology_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransferCohomology_naturality

#check TopComb.Cech.GCovering.nerveTransfer
/-- info: 'TopComb.Cech.GCovering.nerveTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveTransfer

#check TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_nerveTransfer
/-- info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_nerveTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_nerveTransfer

#check TopComb.Cech.transferNatTrans
/-- info: 'TopComb.Cech.transferNatTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.transferNatTrans

#check TopComb.Cech.ι_colimMap_transferNatTrans
/-- info: 'TopComb.Cech.ι_colimMap_transferNatTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_colimMap_transferNatTrans

#check TopComb.Cech.cohomologyMap_congr
/-- info: 'TopComb.Cech.cohomologyMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_congr

#check TopComb.Cech.quotientProjCohomologyMap
/-- info: 'TopComb.Cech.quotientProjCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientProjCohomologyMap

#check TopComb.Cech.subset_preimage_smul
/-- info: 'TopComb.Cech.subset_preimage_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subset_preimage_smul

#check TopComb.Cech.smulCohomologyMap
/-- info: 'TopComb.Cech.smulCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulCohomologyMap

#check TopComb.Cech.smulCohomologyMap_one
/-- info: 'TopComb.Cech.smulCohomologyMap_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulCohomologyMap_one

#check TopComb.Cech.smulCohomologyMap_mul
/-- info: 'TopComb.Cech.smulCohomologyMap_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulCohomologyMap_mul

#check TopComb.Cech.quotientProjCohomologyMap_comp_smulCohomologyMap
/-- info: 'TopComb.Cech.quotientProjCohomologyMap_comp_smulCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientProjCohomologyMap_comp_smulCohomologyMap

#check TopComb.Cech.cohomologyRep
/-- info: 'TopComb.Cech.cohomologyRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRep

#check TopComb.Cech.cohomologyRep_apply
/-- info: 'TopComb.Cech.cohomologyRep_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRep_apply

#check TopComb.Cech.mem_cohomologyRep_invariants_iff
/-- info: 'TopComb.Cech.mem_cohomologyRep_invariants_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_cohomologyRep_invariants_iff

#check TopComb.Cech.quotientProjCohomologyMap_mem_invariants
/-- info: 'TopComb.Cech.quotientProjCohomologyMap_mem_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientProjCohomologyMap_mem_invariants

#check TopComb.Cech.ι_orbitCohomologyIso_hom_quotientProjCohomologyMap
/-- info: 'TopComb.Cech.ι_orbitCohomologyIso_hom_quotientProjCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitCohomologyIso_hom_quotientProjCohomologyMap

#check TopComb.Cech.toCohomology_cohomologyIsoCovering_hom_smulCohomologyMap
/-- info: 'TopComb.Cech.toCohomology_cohomologyIsoCovering_hom_smulCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cohomologyIsoCovering_hom_smulCohomologyMap

#check TopComb.Cech.regularCohomologyIso
/-- info: 'TopComb.Cech.regularCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.regularCohomologyIso

#check TopComb.Cech.regularOrbitCohomologyIso
/-- info: 'TopComb.Cech.regularOrbitCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.regularOrbitCohomologyIso

#check TopComb.Cech.ι_regularCohomologyIso_hom
/-- info: 'TopComb.Cech.ι_regularCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_regularCohomologyIso_hom

#check TopComb.Cech.ι_regularOrbitCohomologyIso_hom
/-- info: 'TopComb.Cech.ι_regularOrbitCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_regularOrbitCohomologyIso_hom

#check TopComb.Cech.regularCohomology_hom_ext
/-- info: 'TopComb.Cech.regularCohomology_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.regularCohomology_hom_ext

#check TopComb.Cech.regularOrbitCohomology_hom_ext
/-- info: 'TopComb.Cech.regularOrbitCohomology_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.regularOrbitCohomology_hom_ext

#check TopComb.Cech.ι_regularOrbitCohomologyIso_hom_quotientProjCohomologyMap
/-- info: 'TopComb.Cech.ι_regularOrbitCohomologyIso_hom_quotientProjCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_regularOrbitCohomologyIso_hom_quotientProjCohomologyMap

#check TopComb.Cech.ι_regularCohomologyIso_hom_smulCohomologyMap
/-- info: 'TopComb.Cech.ι_regularCohomologyIso_hom_smulCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_regularCohomologyIso_hom_smulCohomologyMap

#check TopComb.Cech.transferCohomology
/-- info: 'TopComb.Cech.transferCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.transferCohomology

#check TopComb.Cech.ι_regularCohomologyIso_hom_transferCohomology
/-- info: 'TopComb.Cech.ι_regularCohomologyIso_hom_transferCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_regularCohomologyIso_hom_transferCohomology

#check TopComb.Cech.quotientProjCohomologyMap_comp_transferCohomology
/-- info: 'TopComb.Cech.quotientProjCohomologyMap_comp_transferCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientProjCohomologyMap_comp_transferCohomology

#check TopComb.Cech.transferCohomology_comp_quotientProjCohomologyMap
/-- info: 'TopComb.Cech.transferCohomology_comp_quotientProjCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.transferCohomology_comp_quotientProjCohomologyMap

#check TopComb.Cech.transferCohomology_quotientProjCohomologyMap
/-- info: 'TopComb.Cech.transferCohomology_quotientProjCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.transferCohomology_quotientProjCohomologyMap

#check TopComb.Cech.quotientProjCohomologyMap_transferCohomology_of_mem_invariants
/-- info: 'TopComb.Cech.quotientProjCohomologyMap_transferCohomology_of_mem_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientProjCohomologyMap_transferCohomology_of_mem_invariants

#check TopComb.Cech.bijective_quotientProjCohomologyMap_invariants
/-- info: 'TopComb.Cech.bijective_quotientProjCohomologyMap_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_quotientProjCohomologyMap_invariants

#check TopComb.Cech.bijective_transferCohomology_invariants
/-- info: 'TopComb.Cech.bijective_transferCohomology_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_transferCohomology_invariants

#check TopComb.Cech.injective_quotientProjCohomologyMap
/-- info: 'TopComb.Cech.injective_quotientProjCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_quotientProjCohomologyMap

#check TopComb.Cech.ker_transferCohomology_eq_ker_sum_smulCohomologyMap
/-- info: 'TopComb.Cech.ker_transferCohomology_eq_ker_sum_smulCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ker_transferCohomology_eq_ker_sum_smulCohomologyMap

#check TopComb.Cech.continuousConstSMul_subgroup
/-- info: 'TopComb.Cech.continuousConstSMul_subgroup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousConstSMul_subgroup

#check TopComb.Cech.GCovering.restrict
/-- info: 'TopComb.Cech.GCovering.restrict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.restrict

#check TopComb.Cech.GCovering.restrict_sets
/-- info: 'TopComb.Cech.GCovering.restrict_sets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.restrict_sets

#check TopComb.Cech.GCovering.restrictVertex
/-- info: 'TopComb.Cech.GCovering.restrictVertex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.restrictVertex

#check TopComb.Cech.GCovering.unrestrictVertex
/-- info: 'TopComb.Cech.GCovering.unrestrictVertex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.unrestrictVertex

#check TopComb.Cech.GCovering.isProjection_restrictVertex
/-- info: 'TopComb.Cech.GCovering.isProjection_restrictVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjection_restrictVertex

#check TopComb.Cech.GCovering.isProjection_unrestrictVertex
/-- info: 'TopComb.Cech.GCovering.isProjection_unrestrictVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjection_unrestrictVertex

#check TopComb.Cech.GCovering.restrictVertex_smul
/-- info: 'TopComb.Cech.GCovering.restrictVertex_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.restrictVertex_smul

#check TopComb.Cech.GCovering.unrestrictVertex_smul
/-- info: 'TopComb.Cech.GCovering.unrestrictVertex_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.unrestrictVertex_smul

#check TopComb.Cech.GCovering.orbitQuotientSubgroupLinearOrder
/-- info: 'TopComb.Cech.GCovering.orbitQuotientSubgroupLinearOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitQuotientSubgroupLinearOrder

#check TopComb.Cech.restrictFunctor
/-- info: 'TopComb.Cech.restrictFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictFunctor

#check TopComb.Cech.regularRestrict
/-- info: 'TopComb.Cech.regularRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.regularRestrict

#check TopComb.Cech.final_regularRestrict
/-- info: 'TopComb.Cech.final_regularRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.final_regularRestrict

#check TopComb.Cech.GCovering.subgroupOrbitSimplicialMap
/-- info: 'TopComb.Cech.GCovering.subgroupOrbitSimplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subgroupOrbitSimplicialMap

#check TopComb.Cech.GCovering.subgroupOrbitSimplicialMap_mk
/-- info: 'TopComb.Cech.GCovering.subgroupOrbitSimplicialMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subgroupOrbitSimplicialMap_mk

#check TopComb.Cech.GCovering.subgroupOrbitSimplicialMap_mapsTo
/-- info: 'TopComb.Cech.GCovering.subgroupOrbitSimplicialMap_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subgroupOrbitSimplicialMap_mapsTo

#check TopComb.Cech.GCovering.restrictQuotientSimplicialMap
/-- info: 'TopComb.Cech.GCovering.restrictQuotientSimplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.restrictQuotientSimplicialMap

#check TopComb.Cech.GCovering.restrictQuotientSimplicialMap_mapsTo
/-- info: 'TopComb.Cech.GCovering.restrictQuotientSimplicialMap_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.restrictQuotientSimplicialMap_mapsTo

#check TopComb.Cech.GCovering.nerveSubgroupQuotient
/-- info: 'TopComb.Cech.GCovering.nerveSubgroupQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveSubgroupQuotient

#check TopComb.Cech.GCovering.nerveSubgroupTransfer
/-- info: 'TopComb.Cech.GCovering.nerveSubgroupTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveSubgroupTransfer

#check TopComb.Cech.GCovering.nerveSubgroupQuotient_comp_nerveSubgroupTransfer
/-- info: 'TopComb.Cech.GCovering.nerveSubgroupQuotient_comp_nerveSubgroupTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveSubgroupQuotient_comp_nerveSubgroupTransfer

#check TopComb.Cech.subgroupQuotientNatTrans
/-- info: 'TopComb.Cech.subgroupQuotientNatTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subgroupQuotientNatTrans

#check TopComb.Cech.subgroupTransferNatTrans
/-- info: 'TopComb.Cech.subgroupTransferNatTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subgroupTransferNatTrans

#check TopComb.Cech.continuous_subgroupOrbitMap
/-- info: 'TopComb.Cech.continuous_subgroupOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_subgroupOrbitMap

#check TopComb.Cech.image_mk_subset_preimage_subgroupOrbitMap
/-- info: 'TopComb.Cech.image_mk_subset_preimage_subgroupOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_mk_subset_preimage_subgroupOrbitMap

#check TopComb.Cech.subgroupQuotientCohomologyMap
/-- info: 'TopComb.Cech.subgroupQuotientCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subgroupQuotientCohomologyMap

#check TopComb.Cech.GCovering.orbitSet_subgroupOrbitSimplicialMap
/-- info: 'TopComb.Cech.GCovering.orbitSet_subgroupOrbitSimplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSet_subgroupOrbitSimplicialMap

#check TopComb.Cech.GCovering.subgroupOrbitProjection
/-- info: 'TopComb.Cech.GCovering.subgroupOrbitProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subgroupOrbitProjection

#check TopComb.Cech.GCovering.isProjectionAlong_subgroupOrbitProjection
/-- info: 'TopComb.Cech.GCovering.isProjectionAlong_subgroupOrbitProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjectionAlong_subgroupOrbitProjection

#check TopComb.Cech.GCovering.isProjectionAlong_subgroupOrbitProjection_cohomologyMap_comp
/-- info: 'TopComb.Cech.GCovering.isProjectionAlong_subgroupOrbitProjection_cohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjectionAlong_subgroupOrbitProjection_cohomologyMap_comp

#check TopComb.Cech.regularSubgroupOrbitCohomologyIso
/-- info: 'TopComb.Cech.regularSubgroupOrbitCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.regularSubgroupOrbitCohomologyIso

#check TopComb.Cech.ι_regularSubgroupOrbitCohomologyIso_hom
/-- info: 'TopComb.Cech.ι_regularSubgroupOrbitCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_regularSubgroupOrbitCohomologyIso_hom

#check TopComb.Cech.regularSubgroupOrbitCohomology_hom_ext
/-- info: 'TopComb.Cech.regularSubgroupOrbitCohomology_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.regularSubgroupOrbitCohomology_hom_ext

#check TopComb.Cech.ι_regularOrbitCohomologyIso_hom_subgroupQuotientCohomologyMap
/-- info: 'TopComb.Cech.ι_regularOrbitCohomologyIso_hom_subgroupQuotientCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_regularOrbitCohomologyIso_hom_subgroupQuotientCohomologyMap

#check TopComb.Cech.subgroupTransferCohomology
/-- info: 'TopComb.Cech.subgroupTransferCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subgroupTransferCohomology

#check TopComb.Cech.ι_regularSubgroupOrbitCohomologyIso_hom_subgroupTransferCohomology
/-- info: 'TopComb.Cech.ι_regularSubgroupOrbitCohomologyIso_hom_subgroupTransferCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_regularSubgroupOrbitCohomologyIso_hom_subgroupTransferCohomology

#check TopComb.Cech.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology
/-- info: 'TopComb.Cech.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology

#check TopComb.Cech.subgroupTransferCohomology_subgroupQuotientCohomologyMap
/-- info: 'TopComb.Cech.subgroupTransferCohomology_subgroupQuotientCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subgroupTransferCohomology_subgroupQuotientCohomologyMap

#check TopComb.Cech.injective_subgroupQuotientCohomologyMap
/-- info: 'TopComb.Cech.injective_subgroupQuotientCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_subgroupQuotientCohomologyMap

#check TopComb.Cech.cohomologyMap_subgroupOrbitMap_eq
/-- info: 'TopComb.Cech.cohomologyMap_subgroupOrbitMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_subgroupOrbitMap_eq

#check TopComb.Cech.injective_subgroupQuotientCohomologyMap_empty
/-- info: 'TopComb.Cech.injective_subgroupQuotientCohomologyMap_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_subgroupQuotientCohomologyMap_empty
