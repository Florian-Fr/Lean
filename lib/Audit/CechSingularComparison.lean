module

import TopComb.Cech.SingularComparisonNaturality
import TopComb.Cech.SingularComparisonReindex
import TopComb.Cech.SingularComparisonIso

/-! # Axiom audit of the library: comparison of Čech and singular cohomology

Prints the comparison map from the Čech cohomology of the nerves of open coverings to singular
cohomology, its naturality, Leray's theorem for families of open sets with acyclic intersections,
and the agreement of Čech and singular cohomology for spaces with good coverings (in particular
for the open subsets of real normed spaces), with the lemmas they rest on, and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/CechSingularComparison.lean`. -/

#check TopComb.Cech.familyNerve
/-- info: 'TopComb.Cech.familyNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyNerve

#check TopComb.Cech.mem_familyNerve
/-- info: 'TopComb.Cech.mem_familyNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_familyNerve

#check TopComb.Cech.familyFace
/-- info: 'TopComb.Cech.familyFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyFace

#check TopComb.Cech.nonempty_of_mem
/-- info: 'TopComb.Cech.nonempty_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_of_mem

#check TopComb.Cech.nonempty_of_subset
/-- info: 'TopComb.Cech.nonempty_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_of_subset

#check TopComb.Cech.map_familyFace
/-- info: 'TopComb.Cech.map_familyFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.map_familyFace

#check TopComb.Cech.card_familyFace
/-- info: 'TopComb.Cech.card_familyFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_familyFace

#check TopComb.Cech.familyFace_mem
/-- info: 'TopComb.Cech.familyFace_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyFace_mem

#check TopComb.Cech.familyCell
/-- info: 'TopComb.Cech.familyCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyCell

#check TopComb.Cech.familyFace_erase
/-- info: 'TopComb.Cech.familyFace_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyFace_erase

#check TopComb.Cech.familyCell_val
/-- info: 'TopComb.Cech.familyCell_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyCell_val

#check TopComb.Cech.familyDoubleComplex
/-- info: 'TopComb.Cech.familyDoubleComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyDoubleComplex

#check TopComb.Cech.familyChains
/-- info: 'TopComb.Cech.familyChains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyChains

#check TopComb.Cech.nonempty_iInter_of_simplex
/-- info: 'TopComb.Cech.nonempty_iInter_of_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_iInter_of_simplex

#check TopComb.Cech.nerveAugmentationSummand
/-- info: 'TopComb.Cech.nerveAugmentationSummand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveAugmentationSummand

#check TopComb.Cech.nerveAugmentationF
/-- info: 'TopComb.Cech.nerveAugmentationF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveAugmentationF

#check TopComb.Cech.familyCell_face
/-- info: 'TopComb.Cech.familyCell_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyCell_face

#check TopComb.Cech.card_filter_lt_familyCell
/-- info: 'TopComb.Cech.card_filter_lt_familyCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_filter_lt_familyCell

#check TopComb.Cech.ι_nerveAugmentationSummand
/-- info: 'TopComb.Cech.ι_nerveAugmentationSummand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_nerveAugmentationSummand

#check TopComb.Cech.ι_nerveAugmentationF
/-- info: 'TopComb.Cech.ι_nerveAugmentationF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_nerveAugmentationF

#check TopComb.Cech.boundary_familyCell
/-- info: 'TopComb.Cech.boundary_familyCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.boundary_familyCell

#check TopComb.Cech.cechι
/-- info: 'TopComb.Cech.cechι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι

#check TopComb.Cech.cechι_hom_ext
/-- info: 'TopComb.Cech.cechι_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι_hom_ext

#check TopComb.Cech.cechι_map
/-- info: 'TopComb.Cech.cechι_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι_map

#check TopComb.Cech.cechι_nerveAugmentationSummand
/-- info: 'TopComb.Cech.cechι_nerveAugmentationSummand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι_nerveAugmentationSummand

#check TopComb.Cech.cechι_nerveAugmentationSummand'
/-- info: 'TopComb.Cech.cechι_nerveAugmentationSummand'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι_nerveAugmentationSummand'

#check TopComb.Cech.nerveAugmentationF_comm
/-- info: 'TopComb.Cech.nerveAugmentationF_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveAugmentationF_comm

#check TopComb.Cech.cechι_d
/-- info: 'TopComb.Cech.cechι_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι_d

#check TopComb.Cech.nerveAugmentation
/-- info: 'TopComb.Cech.nerveAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveAugmentation

#check TopComb.Cech.d_comp_nerveAugmentationF
/-- info: 'TopComb.Cech.d_comp_nerveAugmentationF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.d_comp_nerveAugmentationF

#check TopComb.Cech.flip_d_comp_nerveAugmentation
/-- info: 'TopComb.Cech.flip_d_comp_nerveAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.flip_d_comp_nerveAugmentation

#check TopComb.Cech.familyAugmentation
/-- info: 'TopComb.Cech.familyAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyAugmentation

#check TopComb.Cech.projective_of_isColimit_cofan
/-- info: 'TopComb.Cech.projective_of_isColimit_cofan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_of_isColimit_cofan

#check TopComb.Cech.projective_cechSingularChains_X
/-- info: 'TopComb.Cech.projective_cechSingularChains_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_cechSingularChains_X

#check TopComb.Cech.projective_familyDoubleComplex_X_X
/-- info: 'TopComb.Cech.projective_familyDoubleComplex_X_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_familyDoubleComplex_X_X

#check TopComb.Cech.projective_familyTotal_X
/-- info: 'TopComb.Cech.projective_familyTotal_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_familyTotal_X

#check TopComb.Cech.projective_singular_X
/-- info: 'TopComb.Cech.projective_singular_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_singular_X

#check TopComb.Cech.isIso_cohomologyMap_cechTotalAugmentation
/-- info: 'TopComb.Cech.isIso_cohomologyMap_cechTotalAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_cechTotalAugmentation

#check TopComb.Cech.ιTotal_familyAugmentation_f_zero
/-- info: 'TopComb.Cech.ιTotal_familyAugmentation_f_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ιTotal_familyAugmentation_f_zero

#check TopComb.Cech.ιTotal_familyAugmentation_f_succ
/-- info: 'TopComb.Cech.ιTotal_familyAugmentation_f_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ιTotal_familyAugmentation_f_succ

#check TopComb.Cech.cechι_map_of
/-- info: 'TopComb.Cech.cechι_map_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι_map_of

#check TopComb.Cech.familyNerveMap_mem
/-- info: 'TopComb.Cech.familyNerveMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyNerveMap_mem

#check TopComb.Cech.familyNerveMap
/-- info: 'TopComb.Cech.familyNerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyNerveMap

#check TopComb.Cech.mapsTo_inf
/-- info: 'TopComb.Cech.mapsTo_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_inf

#check TopComb.Cech.infMap
/-- info: 'TopComb.Cech.infMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.infMap

#check TopComb.Cech.familyNerveMap_strictMono
/-- info: 'TopComb.Cech.familyNerveMap_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyNerveMap_strictMono

#check TopComb.Cech.cechTotalMap_comp_familyAugmentation
/-- info: 'TopComb.Cech.cechTotalMap_comp_familyAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechTotalMap_comp_familyAugmentation

#check TopComb.Cech.familyComparison
/-- info: 'TopComb.Cech.familyComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyComparison

#check TopComb.Cech.familyComparison_naturality
/-- info: 'TopComb.Cech.familyComparison_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyComparison_naturality

#check TopComb.Cech.toNerveMap
/-- info: 'TopComb.Cech.toNerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMap

#check TopComb.Cech.cohomologyMap_toNerveMap_eq
/-- info: 'TopComb.Cech.cohomologyMap_toNerveMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_toNerveMap_eq

#check TopComb.Cech.toNerveMap_comparison_eq
/-- info: 'TopComb.Cech.toNerveMap_comparison_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMap_comparison_eq

#check TopComb.Cech.coveringFamily
/-- info: 'TopComb.Cech.coveringFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coveringFamily

#check TopComb.Cech.coe_coveringFamily_of_mem
/-- info: 'TopComb.Cech.coe_coveringFamily_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_coveringFamily_of_mem

#check TopComb.Cech.coe_coveringFamily_subset
/-- info: 'TopComb.Cech.coe_coveringFamily_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_coveringFamily_subset

#check TopComb.Cech.mem_of_nonempty_coveringFamily
/-- info: 'TopComb.Cech.mem_of_nonempty_coveringFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_of_nonempty_coveringFamily

#check TopComb.Cech.iUnion_coveringFamily
/-- info: 'TopComb.Cech.iUnion_coveringFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.iUnion_coveringFamily

#check TopComb.Cech.coveringVertex
/-- info: 'TopComb.Cech.coveringVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coveringVertex

#check TopComb.Cech.coe_coveringFamily_subset_coveringVertex
/-- info: 'TopComb.Cech.coe_coveringFamily_subset_coveringVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_coveringFamily_subset_coveringVertex

#check TopComb.Cech.singularCohomologyOf
/-- info: 'TopComb.Cech.singularCohomologyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularCohomologyOf

#check TopComb.Cech.singularCohomologyOf_eq
/-- info: 'TopComb.Cech.singularCohomologyOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularCohomologyOf_eq

#check TopComb.Cech.coveringLeg
/-- info: 'TopComb.Cech.coveringLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coveringLeg

#check TopComb.Cech.unionFamily
/-- info: 'TopComb.Cech.unionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionFamily

#check TopComb.Cech.coe_unionFamily_subset
/-- info: 'TopComb.Cech.coe_unionFamily_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_unionFamily_subset

#check TopComb.Cech.mem_of_nonempty_unionFamily
/-- info: 'TopComb.Cech.mem_of_nonempty_unionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_of_nonempty_unionFamily

#check TopComb.Cech.unionVertex
/-- info: 'TopComb.Cech.unionVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionVertex

#check TopComb.Cech.coe_unionFamily_subset_unionVertex
/-- info: 'TopComb.Cech.coe_unionFamily_subset_unionVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_unionFamily_subset_unionVertex

#check TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_coveringLeg
/-- info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_coveringLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_coveringLeg

#check TopComb.Cech.comparisonCocone
/-- info: 'TopComb.Cech.comparisonCocone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.comparisonCocone

#check TopComb.Cech.cechToSingular
/-- info: 'TopComb.Cech.cechToSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechToSingular

#check TopComb.Cech.toCohomology_cechToSingular
/-- info: 'TopComb.Cech.toCohomology_cechToSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cechToSingular

#check TopComb.Cech.mapsTo_inf_map
/-- info: 'TopComb.Cech.mapsTo_inf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_inf_map

#check TopComb.Cech.reindexInfMap
/-- info: 'TopComb.Cech.reindexInfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexInfMap

#check TopComb.Cech.map_cechDoubleComplexι_congr
/-- info: 'TopComb.Cech.map_cechDoubleComplexι_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.map_cechDoubleComplexι_congr

#check TopComb.Cech.reindexInfMap_comp_map
/-- info: 'TopComb.Cech.reindexInfMap_comp_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexInfMap_comp_map

#check TopComb.Cech.reindex_d_term
/-- info: 'TopComb.Cech.reindex_d_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindex_d_term

#check TopComb.Cech.reindexColumnMap
/-- info: 'TopComb.Cech.reindexColumnMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexColumnMap

#check TopComb.Cech.ι_reindexColumnMap
/-- info: 'TopComb.Cech.ι_reindexColumnMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_reindexColumnMap

#check TopComb.Cech.card_filter_lt_map
/-- info: 'TopComb.Cech.card_filter_lt_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_filter_lt_map

#check TopComb.Cech.reindexDoubleComplexMap
/-- info: 'TopComb.Cech.reindexDoubleComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexDoubleComplexMap

#check TopComb.Cech.reindexDoubleComplexMap_f
/-- info: 'TopComb.Cech.reindexDoubleComplexMap_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexDoubleComplexMap_f

#check TopComb.Cech.reindexColumnMap_zero_comp_cechAugmentation
/-- info: 'TopComb.Cech.reindexColumnMap_zero_comp_cechAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexColumnMap_zero_comp_cechAugmentation

#check TopComb.Cech.reindexTotalMap
/-- info: 'TopComb.Cech.reindexTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexTotalMap

#check TopComb.Cech.reindexTotalMap_comp_cechTotalAugmentation
/-- info: 'TopComb.Cech.reindexTotalMap_comp_cechTotalAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexTotalMap_comp_cechTotalAugmentation

#check TopComb.Cech.reindexNerveMap_mem
/-- info: 'TopComb.Cech.reindexNerveMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexNerveMap_mem

#check TopComb.Cech.reindexNerveMap
/-- info: 'TopComb.Cech.reindexNerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexNerveMap

#check TopComb.Cech.reindexNerveMap_strictMono
/-- info: 'TopComb.Cech.reindexNerveMap_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexNerveMap_strictMono

#check TopComb.Cech.cechι_map_of'
/-- info: 'TopComb.Cech.cechι_map_of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechι_map_of'

#check TopComb.Cech.reindexTotalMap_comp_familyAugmentation
/-- info: 'TopComb.Cech.reindexTotalMap_comp_familyAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexTotalMap_comp_familyAugmentation

#check TopComb.Cech.familyComparison_reindex
/-- info: 'TopComb.Cech.familyComparison_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyComparison_reindex

#check TopComb.Cech.toNerveMapAlong
/-- info: 'TopComb.Cech.toNerveMapAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMapAlong

#check TopComb.Cech.cohomologyMap_toNerveMapAlong_eq
/-- info: 'TopComb.Cech.cohomologyMap_toNerveMapAlong_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_toNerveMapAlong_eq

#check TopComb.Cech.toNerveMapAlong_comparison_eq
/-- info: 'TopComb.Cech.toNerveMapAlong_comparison_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMapAlong_comparison_eq

#check TopComb.Cech.comapFamily
/-- info: 'TopComb.Cech.comapFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.comapFamily

#check TopComb.Cech.iUnion_comapFamily
/-- info: 'TopComb.Cech.iUnion_comapFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.iUnion_comapFamily

#check TopComb.Cech.nonempty_coveringFamily_of_comapFamily
/-- info: 'TopComb.Cech.nonempty_coveringFamily_of_comapFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_coveringFamily_of_comapFamily

#check TopComb.Cech.comapVertex
/-- info: 'TopComb.Cech.comapVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.comapVertex

#check TopComb.Cech.coe_comapFamily_subset_comapVertex
/-- info: 'TopComb.Cech.coe_comapFamily_subset_comapVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_comapFamily_subset_comapVertex

#check TopComb.Cech.sumFamily
/-- info: 'TopComb.Cech.sumFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sumFamily

#check TopComb.Cech.iUnion_sumFamily
/-- info: 'TopComb.Cech.iUnion_sumFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.iUnion_sumFamily

#check TopComb.Cech.sumVertex
/-- info: 'TopComb.Cech.sumVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sumVertex

#check TopComb.Cech.coe_sumFamily_subset_sumVertex
/-- info: 'TopComb.Cech.coe_sumFamily_subset_sumVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_sumFamily_subset_sumVertex

#check TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_coveringLeg
/-- info: 'TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_coveringLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_coveringLeg

#check TopComb.Cech.cohomologyMap_comp_cechToSingular
/-- info: 'TopComb.Cech.cohomologyMap_comp_cechToSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp_cechToSingular

#check TopComb.Cech.columnAugmentation
/-- info: 'TopComb.Cech.columnAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.columnAugmentation

#check TopComb.Cech.columnAugmentation_f_zero
/-- info: 'TopComb.Cech.columnAugmentation_f_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.columnAugmentation_f_zero

#check TopComb.Cech.ι_columnAugmentation
/-- info: 'TopComb.Cech.ι_columnAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_columnAugmentation

#check TopComb.Cech.nonempty_iInter_of_simplex'
/-- info: 'TopComb.Cech.nonempty_iInter_of_simplex'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_iInter_of_simplex'

#check TopComb.Cech.isZero_cechSingularChains_X
/-- info: 'TopComb.Cech.isZero_cechSingularChains_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isZero_cechSingularChains_X

#check TopComb.Cech.isZero_cechSingularChains_homology
/-- info: 'TopComb.Cech.isZero_cechSingularChains_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isZero_cechSingularChains_homology

#check TopComb.Cech.isIso_of_isColimit_cofan
/-- info: 'TopComb.Cech.isIso_of_isColimit_cofan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_of_isColimit_cofan

#check TopComb.Cech.isColimitCofanOfIsZero
/-- info: 'TopComb.Cech.isColimitCofanOfIsZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isColimitCofanOfIsZero

#check TopComb.Cech.cellIndex
/-- info: 'TopComb.Cech.cellIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cellIndex

#check TopComb.Cech.nonempty_cellIndex
/-- info: 'TopComb.Cech.nonempty_cellIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_cellIndex

#check TopComb.Cech.familyFace_map_subtype
/-- info: 'TopComb.Cech.familyFace_map_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyFace_map_subtype

#check TopComb.Cech.familyCell_cellIndex
/-- info: 'TopComb.Cech.familyCell_cellIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyCell_cellIndex

#check TopComb.Cech.cellIndex_familyCell
/-- info: 'TopComb.Cech.cellIndex_familyCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cellIndex_familyCell

#check TopComb.Cech.HasAcyclicIntersections
/-- info: 'TopComb.Cech.HasAcyclicIntersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasAcyclicIntersections

#check TopComb.Cech.hasAcyclicIntersections_of_contractible
/-- info: 'TopComb.Cech.hasAcyclicIntersections_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasAcyclicIntersections_of_contractible

#check TopComb.Cech.intersectionHomologyIso
/-- info: 'TopComb.Cech.intersectionHomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intersectionHomologyIso

#check TopComb.Cech.columnLeg
/-- info: 'TopComb.Cech.columnLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.columnLeg

#check TopComb.Cech.columnLeg_eq
/-- info: 'TopComb.Cech.columnLeg_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.columnLeg_eq

#check TopComb.Cech.nonempty_of_card
/-- info: 'TopComb.Cech.nonempty_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_of_card

#check TopComb.Cech.cellValue
/-- info: 'TopComb.Cech.cellValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cellValue

#check TopComb.Cech.cellValue_congr
/-- info: 'TopComb.Cech.cellValue_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cellValue_congr

#check TopComb.Cech.isColimitColumnLeg
/-- info: 'TopComb.Cech.isColimitColumnLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isColimitColumnLeg

#check TopComb.Cech.isIso_homologyMap_columnAugmentation
/-- info: 'TopComb.Cech.isIso_homologyMap_columnAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_homologyMap_columnAugmentation

#check TopComb.Cech.quasiIso_columnAugmentation
/-- info: 'TopComb.Cech.quasiIso_columnAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quasiIso_columnAugmentation

#check TopComb.Cech.nerveAugmentationHom
/-- info: 'TopComb.Cech.nerveAugmentationHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveAugmentationHom

#check TopComb.Cech.flipEvalIso
/-- info: 'TopComb.Cech.flipEvalIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.flipEvalIso

#check TopComb.Cech.map_nerveAugmentationHom
/-- info: 'TopComb.Cech.map_nerveAugmentationHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.map_nerveAugmentationHom

#check TopComb.Cech.quasiIso_map_nerveAugmentationHom
/-- info: 'TopComb.Cech.quasiIso_map_nerveAugmentationHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quasiIso_map_nerveAugmentationHom

#check TopComb.Cech.totalAugmentation_congr
/-- info: 'TopComb.Cech.totalAugmentation_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalAugmentation_congr

#check TopComb.Cech.quasiIso_familyAugmentation
/-- info: 'TopComb.Cech.quasiIso_familyAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quasiIso_familyAugmentation

#check TopComb.Cech.isIso_familyComparison
/-- info: 'TopComb.Cech.isIso_familyComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_familyComparison

#check TopComb.Cech.vertexIndex
/-- info: 'TopComb.Cech.vertexIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.vertexIndex

#check TopComb.Cech.fromNerveMap
/-- info: 'TopComb.Cech.fromNerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fromNerveMap

#check TopComb.Cech.isIso_cohomologyMap_toNerveMap_coveringVertex
/-- info: 'TopComb.Cech.isIso_cohomologyMap_toNerveMap_coveringVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_toNerveMap_coveringVertex

#check TopComb.Cech.isIso_coveringLeg
/-- info: 'TopComb.Cech.isIso_coveringLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_coveringLeg

#check TopComb.Cech.isIso_cechToSingular_of_cofinal
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_cofinal

#check TopComb.Cech.coe_finset_inf_coveringFamily
/-- info: 'TopComb.Cech.coe_finset_inf_coveringFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_finset_inf_coveringFamily

#check TopComb.Cech.isIso_cechToSingular_of_isTopologicalBasis
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_isTopologicalBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_isTopologicalBasis

#check TopComb.Cech.convexBasis
/-- info: 'TopComb.Cech.convexBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.convexBasis

#check TopComb.Cech.isTopologicalBasis_convexBasis
/-- info: 'TopComb.Cech.isTopologicalBasis_convexBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isTopologicalBasis_convexBasis

#check TopComb.Cech.convex_image_iInter_convexBasis
/-- info: 'TopComb.Cech.convex_image_iInter_convexBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.convex_image_iInter_convexBasis

#check TopComb.Cech.isIso_cechToSingular_of_isOpen
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_isOpen
