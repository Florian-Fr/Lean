module

import TopComb.Cech.QuotientVanishing

/-! # Axiom audit of the library: vanishing of the Čech cohomology of orbit spaces

Prints the statements on restrictions of simplicial pairs and eventual vanishing over coverings,
on the Čech cohomology of unions of fixed point sets, and on the vanishing of the Čech cohomology
of orbit spaces in low degrees (Theorem III.7.13 of Bredon's *Introduction to Compact
Transformation Groups*, for groups of prime order, `p`-groups and finite groups, mod `p` and
integral), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechQuotientVanishing.lean`. -/

#check TopComb.Smith.restrictMap
/-- info: 'TopComb.Smith.restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictMap

#check TopComb.Smith.restrictMap_apply_coe
/-- info: 'TopComb.Smith.restrictMap_apply_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictMap_apply_coe

#check TopComb.Smith.restrictMap_mapsTo
/-- info: 'TopComb.Smith.restrictMap_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictMap_mapsTo

#check TopComb.Smith.RelChain.map_eq_of_forall_eq
/-- info: 'TopComb.Smith.RelChain.map_eq_of_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.map_eq_of_forall_eq

#check TopComb.Smith.le_sup_restrictSubcomplex
/-- info: 'TopComb.Smith.le_sup_restrictSubcomplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.le_sup_restrictSubcomplex

#check TopComb.Smith.restrictChainMap_mem_tripleChains
/-- info: 'TopComb.Smith.restrictChainMap_mem_tripleChains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictChainMap_mem_tripleChains

#check TopComb.Smith.suppIn_of_mem_tripleChains
/-- info: 'TopComb.Smith.suppIn_of_mem_tripleChains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.suppIn_of_mem_tripleChains

#check TopComb.Smith.restrictTripleMap
/-- info: 'TopComb.Smith.restrictTripleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictTripleMap

#check TopComb.Smith.restrictTripleMap_comp_tripleInclusion
/-- info: 'TopComb.Smith.restrictTripleMap_comp_tripleInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictTripleMap_comp_tripleInclusion

#check TopComb.Smith.isIso_restrictTripleMap
/-- info: 'TopComb.Smith.isIso_restrictTripleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isIso_restrictTripleMap

#check TopComb.Smith.sup_restrictSubcomplex_mapsTo
/-- info: 'TopComb.Smith.sup_restrictSubcomplex_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sup_restrictSubcomplex_mapsTo

#check TopComb.Smith.restrictTripleMap_naturality
/-- info: 'TopComb.Smith.restrictTripleMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictTripleMap_naturality

#check TopComb.Smith.restrictProj
/-- info: 'TopComb.Smith.restrictProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictProj

#check TopComb.Smith.restrictProj_restrictChainMap
/-- info: 'TopComb.Smith.restrictProj_restrictChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictProj_restrictChainMap

#check TopComb.Smith.restrictChainMap_restrictProj
/-- info: 'TopComb.Smith.restrictChainMap_restrictProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictChainMap_restrictProj

#check TopComb.Smith.restrictProj_eq_zero
/-- info: 'TopComb.Smith.restrictProj_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictProj_eq_zero

#check TopComb.Smith.boundary_restrictProj
/-- info: 'TopComb.Smith.boundary_restrictProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.boundary_restrictProj

#check TopComb.Smith.sum_restrictChainMap_restrictProj
/-- info: 'TopComb.Smith.sum_restrictChainMap_restrictProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sum_restrictChainMap_restrictProj

#check TopComb.Smith.restrictProjChainMap
/-- info: 'TopComb.Smith.restrictProjChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictProjChainMap

#check TopComb.Smith.sum_restrictProjChainMap_comp
/-- info: 'TopComb.Smith.sum_restrictProjChainMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sum_restrictProjChainMap_comp

#check TopComb.Smith.eq_zero_of_forall_restrict
/-- info: 'TopComb.Smith.eq_zero_of_forall_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.eq_zero_of_forall_restrict

#check TopComb.Smith.relChainComplexMap_comm
/-- info: 'TopComb.Smith.relChainComplexMap_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexMap_comm

#check TopComb.Smith.cohomologyMap_relChainComplexMap_comm_apply
/-- info: 'TopComb.Smith.cohomologyMap_relChainComplexMap_comm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_relChainComplexMap_comm_apply

#check TopComb.Smith.injective_cohomologyMap_of_isIso
/-- info: 'TopComb.Smith.injective_cohomologyMap_of_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_cohomologyMap_of_isIso

#check TopComb.Smith.restrictPreimageMap
/-- info: 'TopComb.Smith.restrictPreimageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictPreimageMap

#check TopComb.Smith.restrictPreimageInv
/-- info: 'TopComb.Smith.restrictPreimageInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictPreimageInv

#check TopComb.Smith.restrictPreimageMap_mapsTo
/-- info: 'TopComb.Smith.restrictPreimageMap_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictPreimageMap_mapsTo

#check TopComb.Smith.restrictPreimageInv_mapsTo
/-- info: 'TopComb.Smith.restrictPreimageInv_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrictPreimageInv_mapsTo

#check TopComb.Smith.surjective_cohomologyMap_restrictPreimageMap
/-- info: 'TopComb.Smith.surjective_cohomologyMap_restrictPreimageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_cohomologyMap_restrictPreimageMap

#check TopComb.Smith.restrict_sup_restrictSubcomplex
/-- info: 'TopComb.Smith.restrict_sup_restrictSubcomplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.restrict_sup_restrictSubcomplex

#check TopComb.Cech.exists_map_eq_zero_of_ι_eq_zero
/-- info: 'TopComb.Cech.exists_map_eq_zero_of_ι_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_map_eq_zero_of_ι_eq_zero

#check TopComb.Cech.GCovering.IsEquivProjection
/-- info: 'TopComb.Cech.GCovering.IsEquivProjection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsEquivProjection

#check TopComb.Cech.GCovering.isEquivProjection_id
/-- info: 'TopComb.Cech.GCovering.isEquivProjection_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isEquivProjection_id

#check TopComb.Cech.GCovering.IsEquivProjection.comp
/-- info: 'TopComb.Cech.GCovering.IsEquivProjection.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsEquivProjection.comp

#check TopComb.Cech.GCovering.Refines.isEquivProjection
/-- info: 'TopComb.Cech.GCovering.Refines.isEquivProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.isEquivProjection

#check TopComb.Cech.NerveSystem.cohMap
/-- info: 'TopComb.Cech.NerveSystem.cohMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.cohMap

#check TopComb.Cech.NerveSystem.cohMap_comp_apply
/-- info: 'TopComb.Cech.NerveSystem.cohMap_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.cohMap_comp_apply

#check TopComb.Cech.NerveSystem.ProZero
/-- info: 'TopComb.Cech.NerveSystem.ProZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.ProZero

#check TopComb.Cech.NerveSystem.ProZero.of_natural
/-- info: 'TopComb.Cech.NerveSystem.ProZero.of_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.ProZero.of_natural

#check TopComb.Cech.NerveSystem.withL
/-- info: 'TopComb.Cech.NerveSystem.withL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.withL

#check TopComb.Cech.NerveSystem.proZero_withL_iff
/-- info: 'TopComb.Cech.NerveSystem.proZero_withL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.proZero_withL_iff

#check TopComb.Cech.NerveSystem.IsStable
/-- info: 'TopComb.Cech.NerveSystem.IsStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.IsStable

#check TopComb.Cech.NerveSystem.restrict
/-- info: 'TopComb.Cech.NerveSystem.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.restrict

#check TopComb.Cech.NerveSystem.sup
/-- info: 'TopComb.Cech.NerveSystem.sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.sup

#check TopComb.Cech.NerveSystem.IsStable.preimage
/-- info: 'TopComb.Cech.NerveSystem.IsStable.preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.IsStable.preimage

#check TopComb.Cech.NerveSystem.cohMap_tripleProjection_apply
/-- info: 'TopComb.Cech.NerveSystem.cohMap_tripleProjection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.cohMap_tripleProjection_apply

#check TopComb.Cech.NerveSystem.ProZero.of_sup
/-- info: 'TopComb.Cech.NerveSystem.ProZero.of_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.ProZero.of_sup

#check TopComb.Cech.NerveSystem.ProZero.sup_zero
/-- info: 'TopComb.Cech.NerveSystem.ProZero.sup_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.ProZero.sup_zero

#check TopComb.Cech.NerveSystem.ProZero.sup_succ
/-- info: 'TopComb.Cech.NerveSystem.ProZero.sup_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.ProZero.sup_succ

#check TopComb.Cech.NerveSystem.ProZero.of_restrict
/-- info: 'TopComb.Cech.NerveSystem.ProZero.of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.ProZero.of_restrict

#check TopComb.Cech.NerveSystem.ProZero.restrict_restrict
/-- info: 'TopComb.Cech.NerveSystem.ProZero.restrict_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.ProZero.restrict_restrict

#check TopComb.Cech.NerveSystem.ProZero.sup_restrict
/-- info: 'TopComb.Cech.NerveSystem.ProZero.sup_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.ProZero.sup_restrict

#check TopComb.Cech.NerveSystem.proZero_of_iUnion
/-- info: 'TopComb.Cech.NerveSystem.proZero_of_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.proZero_of_iUnion

#check TopComb.Cech.NerveSystem.nerve
/-- info: 'TopComb.Cech.NerveSystem.nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.nerve

#check TopComb.Cech.NerveSystem.isStable_fixedPoints
/-- info: 'TopComb.Cech.NerveSystem.isStable_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.isStable_fixedPoints

#check TopComb.Cech.NerveSystem.proZero_restrict_fixedPoints
/-- info: 'TopComb.Cech.NerveSystem.proZero_restrict_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.proZero_restrict_fixedPoints

#check TopComb.Cech.NerveSystem.subsingleton_cohomology_of_proZero
/-- info: 'TopComb.Cech.NerveSystem.subsingleton_cohomology_of_proZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.NerveSystem.subsingleton_cohomology_of_proZero

#check TopComb.Cech.GCovering.mem_fixedPoints_of_mem_iInter
/-- info: 'TopComb.Cech.GCovering.mem_fixedPoints_of_mem_iInter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_fixedPoints_of_mem_iInter

#check TopComb.Cech.mem_fixedPoints_top_of_sup_eq_top
/-- info: 'TopComb.Cech.mem_fixedPoints_top_of_sup_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_fixedPoints_top_of_sup_eq_top

#check TopComb.Cech.subsingleton_cohomology_of_iUnion_fixedPoints
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_iUnion_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_iUnion_fixedPoints

#check TopComb.Cech.subsingleton_smithCohomology_of_card_eq_prime
/-- info: 'TopComb.Cech.subsingleton_smithCohomology_of_card_eq_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_smithCohomology_of_card_eq_prime

#check TopComb.Cech.subsingleton_quotient_cohomology_of_card_eq_prime
/-- info: 'TopComb.Cech.subsingleton_quotient_cohomology_of_card_eq_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_of_card_eq_prime

#check TopComb.Cech.card_mul_card_of_sup_eq_top
/-- info: 'TopComb.Cech.card_mul_card_of_sup_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_mul_card_of_sup_eq_top

#check TopComb.Cech.sup_eq_top_of_sup_eq_top
/-- info: 'TopComb.Cech.sup_eq_top_of_sup_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sup_eq_top_of_sup_eq_top

#check TopComb.Cech.subtypeSubtypeHomeomorph
/-- info: 'TopComb.Cech.subtypeSubtypeHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subtypeSubtypeHomeomorph

#check TopComb.Cech.smul_mem_qzVertices_of_mem
/-- info: 'TopComb.Cech.smul_mem_qzVertices_of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_mem_qzVertices_of_mem

#check TopComb.Cech.qzSubgroupMulAction
/-- info: 'TopComb.Cech.qzSubgroupMulAction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.qzSubgroupMulAction

#check TopComb.Cech.coe_qzSubgroup_smul
/-- info: 'TopComb.Cech.coe_qzSubgroup_smul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_qzSubgroup_smul

#check TopComb.Cech.continuousConstSMul_qzSubgroup
/-- info: 'TopComb.Cech.continuousConstSMul_qzSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousConstSMul_qzSubgroup

#check TopComb.Cech.continuousConstSMul_qz
/-- info: 'TopComb.Cech.continuousConstSMul_qz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousConstSMul_qz

#check TopComb.Cech.isClosed_qzVertices
/-- info: 'TopComb.Cech.isClosed_qzVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_qzVertices

#check TopComb.Cech.paracompactSpace_qzVertices
/-- info: 'TopComb.Cech.paracompactSpace_qzVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.paracompactSpace_qzVertices

#check TopComb.Cech.qzTopFixedHomeomorph
/-- info: 'TopComb.Cech.qzTopFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.qzTopFixedHomeomorph

#check TopComb.Cech.qzFixedHomeomorph
/-- info: 'TopComb.Cech.qzFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.qzFixedHomeomorph

#check TopComb.Cech.qzSubgroupFixedHomeomorph
/-- info: 'TopComb.Cech.qzSubgroupFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.qzSubgroupFixedHomeomorph

#check TopComb.Cech.qzQuotientHomeomorph
/-- info: 'TopComb.Cech.qzQuotientHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.qzQuotientHomeomorph

#check TopComb.Cech.subsingleton_cohomology_of_homeomorph
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_homeomorph

#check TopComb.Cech.mk_mem_image_mk_iff
/-- info: 'TopComb.Cech.mk_mem_image_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mk_mem_image_mk_iff

#check TopComb.Cech.preimage_image_mk_eq
/-- info: 'TopComb.Cech.preimage_image_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_image_mk_eq

#check TopComb.Cech.isClosed_image_mk
/-- info: 'TopComb.Cech.isClosed_image_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_image_mk

#check TopComb.Cech.smul_image_mk_subset
/-- info: 'TopComb.Cech.smul_image_mk_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_image_mk_subset

#check TopComb.Cech.subsingleton_quotient_cohomology_of_card
/-- info: 'TopComb.Cech.subsingleton_quotient_cohomology_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_of_card

#check TopComb.Cech.subsingleton_quotient_cohomology_of_isPGroup
/-- info: 'TopComb.Cech.subsingleton_quotient_cohomology_of_isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_of_isPGroup

#check TopComb.Cech.fixedPoints_map_subtype
/-- info: 'TopComb.Cech.fixedPoints_map_subtype' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_map_subtype

#check TopComb.Cech.subsingleton_quotient_cohomology_of_pSubgroups
/-- info: 'TopComb.Cech.subsingleton_quotient_cohomology_of_pSubgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_of_pSubgroups

#check TopComb.Cech.eq_zero_of_nsmul_eq_zero_of_prime
/-- info: 'TopComb.Cech.eq_zero_of_nsmul_eq_zero_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_nsmul_eq_zero_of_prime

#check TopComb.Cech.eq_zero_of_prime_smul_eq_zero_of_subsingleton
/-- info: 'TopComb.Cech.eq_zero_of_prime_smul_eq_zero_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_prime_smul_eq_zero_of_subsingleton

#check TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups_of_le
/-- info: 'TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups_of_le

#check TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups
/-- info: 'TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups
