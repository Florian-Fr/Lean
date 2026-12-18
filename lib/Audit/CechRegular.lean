module

import TopComb.Cech.ImageCover
import TopComb.Cech.Regular
import TopComb.Cech.StarRegular
import TopComb.Cech.FinitisticOrbit

/-!
# Axiom audit for image coverings, regular `G`-coverings and equivariant star refinements

`Cech/ImageCover.lean`, `Cech/Regular.lean`, `Cech/StarRegular.lean` and
`Cech/FinitisticOrbit.lean` (Bredon, *Introduction to Compact Transformation Groups*,
Section III.6: Theorem III.6.1, Lemma III.6.3, finitistic orbit spaces). Every guarded axiom list
is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.GCovering.sUnion_range_diff_empty
/-- info: 'TopComb.Cech.GCovering.sUnion_range_diff_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.sUnion_range_diff_empty

#check @TopComb.Cech.GCovering.imageCover
/-- info: 'TopComb.Cech.GCovering.imageCover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.imageCover

#check @TopComb.Cech.GCovering.mem_imageCover_sets
/-- info: 'TopComb.Cech.GCovering.mem_imageCover_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_imageCover_sets

#check @TopComb.Cech.GCovering.exists_eq_of_vertex
/-- info: 'TopComb.Cech.GCovering.exists_eq_of_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_eq_of_vertex

#check @TopComb.Cech.GCovering.imageCover_primitive_of_conditionA'
/-- info: 'TopComb.Cech.GCovering.imageCover_primitive_of_conditionA'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.imageCover_primitive_of_conditionA'

#check @TopComb.Cech.GCovering.exists_mem_of_mem_nerve
/-- info: 'TopComb.Cech.GCovering.exists_mem_of_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_mem_of_mem_nerve

#check @TopComb.Cech.GCovering.image_choose_mem
/-- info: 'TopComb.Cech.GCovering.image_choose_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.image_choose_mem

#check @TopComb.Cech.GCovering.choose_injective
/-- info: 'TopComb.Cech.GCovering.choose_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.choose_injective

#check @TopComb.Cech.GCovering.isRegular_imageCover
/-- info: 'TopComb.Cech.GCovering.isRegular_imageCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isRegular_imageCover

#check @TopComb.Cech.GCovering.card_le_of_mem_nerve_imageCover
/-- info: 'TopComb.Cech.GCovering.card_le_of_mem_nerve_imageCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.card_le_of_mem_nerve_imageCover

#check @TopComb.Cech.GCovering.dimLE_imageCover
/-- info: 'TopComb.Cech.GCovering.dimLE_imageCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.dimLE_imageCover

#check @TopComb.Cech.GCovering.locallyFinite_imageCover
/-- info: 'TopComb.Cech.GCovering.locallyFinite_imageCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.locallyFinite_imageCover

#check @TopComb.Cech.GCovering.imageCover_refines
/-- info: 'TopComb.Cech.GCovering.imageCover_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.imageCover_refines

#check @TopComb.Cech.sdSdHomeomorph
/-- info: 'TopComb.Cech.sdSdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdHomeomorph

#check @TopComb.Cech.pos_barycentricSubdivisionRealizationHomeomorph
/-- info: 'TopComb.Cech.pos_barycentricSubdivisionRealizationHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pos_barycentricSubdivisionRealizationHomeomorph

#check @TopComb.Cech.pos_sdSdHomeomorph
/-- info: 'TopComb.Cech.pos_sdSdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pos_sdSdHomeomorph

#check @TopComb.Cech.realization_smul_apply
/-- info: 'TopComb.Cech.realization_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.realization_smul_apply

#check @TopComb.Cech.sdSdHomeomorph_symm_smul
/-- info: 'TopComb.Cech.sdSdHomeomorph_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdHomeomorph_symm_smul

#check @TopComb.Cech.sdSdMap
/-- info: 'TopComb.Cech.sdSdMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdMap

#check @TopComb.Cech.sdSdStar
/-- info: 'TopComb.Cech.sdSdStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdStar

#check @TopComb.Cech.mem_sdSdStar
/-- info: 'TopComb.Cech.mem_sdSdStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_sdSdStar

#check @TopComb.Cech.isOpen_sdSdStar
/-- info: 'TopComb.Cech.isOpen_sdSdStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_sdSdStar

#check @TopComb.Cech.exists_mem_sdSdStar
/-- info: 'TopComb.Cech.exists_mem_sdSdStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_mem_sdSdStar

#check @TopComb.Cech.pos_of_mem_sdSdStar
/-- info: 'TopComb.Cech.pos_of_mem_sdSdStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pos_of_mem_sdSdStar

#check @TopComb.Cech.mem_sdSd_of_nonempty
/-- info: 'TopComb.Cech.mem_sdSd_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_sdSd_of_nonempty

#check @TopComb.Cech.sdSdStar_smul
/-- info: 'TopComb.Cech.sdSdStar_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdStar_smul

#check @TopComb.Cech.exists_mem_face
/-- info: 'TopComb.Cech.exists_mem_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_mem_face

#check @TopComb.Cech.locallyFinite_sdSdStar
/-- info: 'TopComb.Cech.locallyFinite_sdSdStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.locallyFinite_sdSdStar

#check @TopComb.Cech.exists_star_sdSdStar
/-- info: 'TopComb.Cech.exists_star_sdSdStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_star_sdSdStar

#check @TopComb.Cech.isRegularAction_sdSd
/-- info: 'TopComb.Cech.isRegularAction_sdSd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRegularAction_sdSd

#check @TopComb.Cech.sdSdCover
/-- info: 'TopComb.Cech.sdSdCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdCover

#check @TopComb.Cech.sdSdCover_isRegular
/-- info: 'TopComb.Cech.sdSdCover_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdCover_isRegular

#check @TopComb.Cech.sdSdCover_locallyFinite
/-- info: 'TopComb.Cech.sdSdCover_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdCover_locallyFinite

#check @TopComb.Cech.sdSdCover_dimLE
/-- info: 'TopComb.Cech.sdSdCover_dimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdCover_dimLE

#check @TopComb.Cech.sdSdCover_refines
/-- info: 'TopComb.Cech.sdSdCover_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdCover_refines

#check @TopComb.Cech.sdSdCover_star
/-- info: 'TopComb.Cech.sdSdCover_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sdSdCover_star

#check @TopComb.Cech.InvIndex
/-- info: 'TopComb.Cech.InvIndex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.InvIndex

#check @TopComb.Cech.instMulActionInvIndex
/-- info: 'TopComb.Cech.instMulActionInvIndex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.instMulActionInvIndex

#check @TopComb.Cech.InvIndex.smul_apply
/-- info: 'TopComb.Cech.InvIndex.smul_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.InvIndex.smul_apply

#check @TopComb.Cech.invSet
/-- info: 'TopComb.Cech.invSet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.invSet

#check @TopComb.Cech.mem_invSet
/-- info: 'TopComb.Cech.mem_invSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_invSet

#check @TopComb.Cech.invSet_smul
/-- info: 'TopComb.Cech.invSet_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.invSet_smul

#check @TopComb.Cech.isOpen_invSet
/-- info: 'TopComb.Cech.isOpen_invSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_invSet

#check @TopComb.Cech.exists_mem_invSet
/-- info: 'TopComb.Cech.exists_mem_invSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_mem_invSet

#check @TopComb.Cech.invSet_subset
/-- info: 'TopComb.Cech.invSet_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.invSet_subset

#check @TopComb.Cech.exists_finset_mem
/-- info: 'TopComb.Cech.exists_finset_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finset_mem

#check @TopComb.Cech.exists_finset_invSet
/-- info: 'TopComb.Cech.exists_finset_invSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_finset_invSet

#check @TopComb.Cech.averageFun
/-- info: 'TopComb.Cech.averageFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.averageFun

#check @TopComb.Cech.averageFun_apply
/-- info: 'TopComb.Cech.averageFun_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.averageFun_apply

#check @TopComb.Cech.exists_ne_zero_of_averageFun_ne_zero
/-- info: 'TopComb.Cech.exists_ne_zero_of_averageFun_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_ne_zero_of_averageFun_ne_zero

#check @TopComb.Cech.locallyFinite_averageFun
/-- info: 'TopComb.Cech.locallyFinite_averageFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.locallyFinite_averageFun

#check @TopComb.Cech.finsum_averageFun
/-- info: 'TopComb.Cech.finsum_averageFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finsum_averageFun

#check @TopComb.Cech.averagePartition
/-- info: 'TopComb.Cech.averagePartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.averagePartition

#check @TopComb.Cech.averagePartition_apply
/-- info: 'TopComb.Cech.averagePartition_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.averagePartition_apply

#check @TopComb.Cech.averagePartition_smul
/-- info: 'TopComb.Cech.averagePartition_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.averagePartition_smul

#check @TopComb.Cech.mem_of_averagePartition_ne_zero
/-- info: 'TopComb.Cech.mem_of_averagePartition_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_of_averagePartition_ne_zero

#check @TopComb.Cech.finsupport_smul
/-- info: 'TopComb.Cech.finsupport_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finsupport_smul

#check @TopComb.Cech.isSimplicialAction_partitionNerve
/-- info: 'TopComb.Cech.isSimplicialAction_partitionNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isSimplicialAction_partitionNerve

#check @TopComb.Cech.partitionNerveMap_smul_val
/-- info: 'TopComb.Cech.partitionNerveMap_smul_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.partitionNerveMap_smul_val

#check @TopComb.Cech.exists_regular_star_refinement
/-- info: 'TopComb.Cech.exists_regular_star_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_regular_star_refinement

#check @TopComb.Cech.exists_regular_refinement
/-- info: 'TopComb.Cech.exists_regular_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_regular_refinement

#check @TopComb.Cech.exists_regular_refinement_of_finitistic
/-- info: 'TopComb.Cech.exists_regular_refinement_of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_regular_refinement_of_finitistic

#check @TopComb.Cech.GCovering.locallyFinite_vertex_iff
/-- info: 'TopComb.Cech.GCovering.locallyFinite_vertex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.locallyFinite_vertex_iff

#check @TopComb.Cech.GCovering.toCovering
/-- info: 'TopComb.Cech.GCovering.toCovering' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.toCovering

#check @TopComb.Cech.GCovering.exists_isStarRefinement
/-- info: 'TopComb.Cech.GCovering.exists_isStarRefinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_isStarRefinement

#check @TopComb.Cech.GCovering.imageOrbitCovering
/-- info: 'TopComb.Cech.GCovering.imageOrbitCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.imageOrbitCovering

#check @TopComb.Cech.GCovering.dimLE_imageOrbitCovering
/-- info: 'TopComb.Cech.GCovering.dimLE_imageOrbitCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.dimLE_imageOrbitCovering

#check @TopComb.Cech.GCovering.imageOrbitCovering_refines
/-- info: 'TopComb.Cech.GCovering.imageOrbitCovering_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.imageOrbitCovering_refines

#check @TopComb.Cech.finitistic_orbitRel_quotient
/-- info: 'TopComb.Cech.finitistic_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_orbitRel_quotient
