module

import TopComb.Cech.OrbitMaps

/-! # Axiom audit of the library: mapping cylinders and the exact sequence of a closed pair

Prints the statements on the topology of mapping cylinders (Hausdorff and paracompact for
paracompact Hausdorff spaces), on the Čech cohomology of a closed subspace and the exact sequence
of a closed pair, on the exact sequence of the pair `(M_f, X)`, and on the fixed sets and orbit
spaces of mapping cylinders of equivariant maps, and Corollary III.7.14 of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechMappingCylinder.lean`. -/

#check TopComb.MappingCylinder.isOpen_of_preimages
/-- info: 'TopComb.MappingCylinder.isOpen_of_preimages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isOpen_of_preimages

#check TopComb.MappingCylinder.eq_mkBase_or_eq_mkCyl
/-- info: 'TopComb.MappingCylinder.eq_mkBase_or_eq_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.eq_mkBase_or_eq_mkCyl

#check TopComb.MappingCylinder.eq_of_mkCyl_eq
/-- info: 'TopComb.MappingCylinder.eq_of_mkCyl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.eq_of_mkCyl_eq

#check TopComb.MappingCylinder.mkCyl_ne_mkBase
/-- info: 'TopComb.MappingCylinder.mkCyl_ne_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkCyl_ne_mkBase

#check TopComb.MappingCylinder.isOpen_image_mkCyl
/-- info: 'TopComb.MappingCylinder.isOpen_image_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isOpen_image_mkCyl

#check TopComb.MappingCylinder.isOpen_lt_one
/-- info: 'TopComb.MappingCylinder.isOpen_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isOpen_lt_one

#check TopComb.MappingCylinder.height
/-- info: 'TopComb.MappingCylinder.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.height

#check TopComb.MappingCylinder.height_mkCyl
/-- info: 'TopComb.MappingCylinder.height_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.height_mkCyl

#check TopComb.MappingCylinder.height_mkBase
/-- info: 'TopComb.MappingCylinder.height_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.height_mkBase

#check TopComb.MappingCylinder.t2Space
/-- info: 'TopComb.MappingCylinder.t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.t2Space

#check TopComb.MappingCylinder.exists_tube
/-- info: 'TopComb.MappingCylinder.exists_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.exists_tube

#check TopComb.MappingCylinder.paracompactSpace
/-- info: 'TopComb.MappingCylinder.paracompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.paracompactSpace

#check TopComb.Cech.GCovering.instDecidableEqMeetVertex
/-- info: 'TopComb.Cech.GCovering.instDecidableEqMeetVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.instDecidableEqMeetVertex

#check TopComb.Cech.GCovering.meetNerve
/-- info: 'TopComb.Cech.GCovering.meetNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetNerve

#check TopComb.Cech.GCovering.mem_meetNerve
/-- info: 'TopComb.Cech.GCovering.mem_meetNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_meetNerve

#check TopComb.Cech.GCovering.meetInclusion
/-- info: 'TopComb.Cech.GCovering.meetInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetInclusion

#check TopComb.Cech.GCovering.meetInclusion_mem_nerveRel
/-- info: 'TopComb.Cech.GCovering.meetInclusion_mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetInclusion_mem_nerveRel

#check TopComb.Cech.GCovering.traceProjection_meets
/-- info: 'TopComb.Cech.GCovering.traceProjection_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceProjection_meets

#check TopComb.Cech.GCovering.traceToMeet
/-- info: 'TopComb.Cech.GCovering.traceToMeet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceToMeet

#check TopComb.Cech.GCovering.meetTrace
/-- info: 'TopComb.Cech.GCovering.meetTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetTrace

#check TopComb.Cech.GCovering.meetToTrace
/-- info: 'TopComb.Cech.GCovering.meetToTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetToTrace

#check TopComb.Cech.GCovering.meetTrace_traceToMeet
/-- info: 'TopComb.Cech.GCovering.meetTrace_traceToMeet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetTrace_traceToMeet

#check TopComb.Cech.GCovering.union_image_traceToMeet_mem
/-- info: 'TopComb.Cech.GCovering.union_image_traceToMeet_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.union_image_traceToMeet_mem

#check TopComb.Cech.GCovering.notMem_bot
/-- info: 'TopComb.Cech.GCovering.notMem_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.notMem_bot

#check TopComb.Cech.GCovering.notMem_subnerve_empty
/-- info: 'TopComb.Cech.GCovering.notMem_subnerve_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.notMem_subnerve_empty

#check TopComb.Cech.GCovering.meetInclusionChainMap
/-- info: 'TopComb.Cech.GCovering.meetInclusionChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetInclusionChainMap

#check TopComb.Cech.GCovering.meetCell
/-- info: 'TopComb.Cech.GCovering.meetCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetCell

#check TopComb.Cech.GCovering.meetCell_vertices
/-- info: 'TopComb.Cech.GCovering.meetCell_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetCell_vertices

#check TopComb.Cech.GCovering.meetCell_injective
/-- info: 'TopComb.Cech.GCovering.meetCell_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetCell_injective

#check TopComb.Cech.GCovering.exists_meetCell
/-- info: 'TopComb.Cech.GCovering.exists_meetCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_meetCell

#check TopComb.Cech.GCovering.relChainMap_meetInclusion
/-- info: 'TopComb.Cech.GCovering.relChainMap_meetInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.relChainMap_meetInclusion

#check TopComb.Cech.GCovering.isIso_meetInclusionChainMap
/-- info: 'TopComb.Cech.GCovering.isIso_meetInclusionChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isIso_meetInclusionChainMap

#check TopComb.Cech.GCovering.traceToMeet_image_mem_bot
/-- info: 'TopComb.Cech.GCovering.traceToMeet_image_mem_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceToMeet_image_mem_bot

#check TopComb.Cech.GCovering.traceToMeet_image_mem
/-- info: 'TopComb.Cech.GCovering.traceToMeet_image_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceToMeet_image_mem

#check TopComb.Cech.GCovering.traceToMeetChainMap
/-- info: 'TopComb.Cech.GCovering.traceToMeetChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceToMeetChainMap

#check TopComb.Cech.GCovering.meetToTraceChainMap
/-- info: 'TopComb.Cech.GCovering.meetToTraceChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetToTraceChainMap

#check TopComb.Cech.GCovering.traceTripleCohomologyMap
/-- info: 'TopComb.Cech.GCovering.traceTripleCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceTripleCohomologyMap

#check TopComb.Cech.GCovering.traceTripleCohomologyMap_eq
/-- info: 'TopComb.Cech.GCovering.traceTripleCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceTripleCohomologyMap_eq

#check TopComb.Cech.GCovering.isIso_cohomologyMap_of_isIso
/-- info: 'TopComb.Cech.GCovering.isIso_cohomologyMap_of_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isIso_cohomologyMap_of_isIso

#check TopComb.Cech.GCovering.isIso_cohomologyMap_traceToMeetChainMap
/-- info: 'TopComb.Cech.GCovering.isIso_cohomologyMap_traceToMeetChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isIso_cohomologyMap_traceToMeetChainMap

#check TopComb.Cech.GCovering.isIso_traceTripleCohomologyMap
/-- info: 'TopComb.Cech.GCovering.isIso_traceTripleCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isIso_traceTripleCohomologyMap

#check TopComb.Cech.traceComparison
/-- info: 'TopComb.Cech.traceComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceComparison

#check TopComb.Cech.cohomologyRestriction
/-- info: 'TopComb.Cech.cohomologyRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRestriction

#check TopComb.Cech.isIso_cohomologyInMap_subtypeVal
/-- info: 'TopComb.Cech.isIso_cohomologyInMap_subtypeVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyInMap_subtypeVal

#check TopComb.Cech.cohomologyInIsoOfClosed
/-- info: 'TopComb.Cech.cohomologyInIsoOfClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosed

#check TopComb.Cech.cohomologyToIn_comp_cohomologyInIsoOfClosed_hom
/-- info: 'TopComb.Cech.cohomologyToIn_comp_cohomologyInIsoOfClosed_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_comp_cohomologyInIsoOfClosed_hom

#check TopComb.Cech.closedConnecting
/-- info: 'TopComb.Cech.closedConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedConnecting

#check TopComb.Cech.exact_closedPair₁
/-- info: 'TopComb.Cech.exact_closedPair₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_closedPair₁

#check TopComb.Cech.exact_closedPair₂
/-- info: 'TopComb.Cech.exact_closedPair₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_closedPair₂

#check TopComb.Cech.exact_closedPair₃
/-- info: 'TopComb.Cech.exact_closedPair₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_closedPair₃

#check TopComb.Cech.injective_cohomologyMapOfSubset_zero
/-- info: 'TopComb.Cech.injective_cohomologyMapOfSubset_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_cohomologyMapOfSubset_zero

#check TopComb.Cech.isIso_cohomologyMap_of_retraction
/-- info: 'TopComb.Cech.isIso_cohomologyMap_of_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_of_retraction

#check TopComb.Cech.subsingleton_cohomology_iff_of_retraction
/-- info: 'TopComb.Cech.subsingleton_cohomology_iff_of_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_iff_of_retraction

#check TopComb.Cech.subsingleton_cohomology_mappingCylinder_iff
/-- info: 'TopComb.Cech.subsingleton_cohomology_mappingCylinder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_mappingCylinder_iff

#check TopComb.Cech.fixedPointsMap
/-- info: 'TopComb.Cech.fixedPointsMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsMap

#check TopComb.Cech.coe_fixedPointsMap
/-- info: 'TopComb.Cech.coe_fixedPointsMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_fixedPointsMap

#check TopComb.Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_iff
/-- info: 'TopComb.Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_iff

#check TopComb.Cech.subsingleton_cohomology_orbits_mappingCylinder_iff
/-- info: 'TopComb.Cech.subsingleton_cohomology_orbits_mappingCylinder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbits_mappingCylinder_iff

#check TopComb.Smith.mono_cohomologyMap_tripleProjection_zero
/-- info: 'TopComb.Smith.mono_cohomologyMap_tripleProjection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mono_cohomologyMap_tripleProjection_zero

#check TopComb.MappingCylinder.slideMap
/-- info: 'TopComb.MappingCylinder.slideMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slideMap

#check TopComb.MappingCylinder.slideMap_mkCyl
/-- info: 'TopComb.MappingCylinder.slideMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slideMap_mkCyl

#check TopComb.MappingCylinder.slideMap_mkBase
/-- info: 'TopComb.MappingCylinder.slideMap_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slideMap_mkBase

#check TopComb.MappingCylinder.slide
/-- info: 'TopComb.MappingCylinder.slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slide

#check TopComb.MappingCylinder.slide_apply
/-- info: 'TopComb.MappingCylinder.slide_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slide_apply

#check TopComb.MappingCylinder.slide_smul
/-- info: 'TopComb.MappingCylinder.slide_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slide_smul

#check TopComb.MappingCylinder.slide_symm_smul
/-- info: 'TopComb.MappingCylinder.slide_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slide_symm_smul

#check TopComb.MappingCylinder.fixedIncl
/-- info: 'TopComb.MappingCylinder.fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.fixedIncl

#check TopComb.MappingCylinder.fixedBase
/-- info: 'TopComb.MappingCylinder.fixedBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.fixedBase

#check TopComb.MappingCylinder.fixedProj
/-- info: 'TopComb.MappingCylinder.fixedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.fixedProj

#check TopComb.MappingCylinder.fixedSlide
/-- info: 'TopComb.MappingCylinder.fixedSlide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.fixedSlide

#check TopComb.MappingCylinder.range_fixedIncl
/-- info: 'TopComb.MappingCylinder.range_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.range_fixedIncl

#check TopComb.MappingCylinder.isClosedEmbedding_fixedIncl
/-- info: 'TopComb.MappingCylinder.isClosedEmbedding_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isClosedEmbedding_fixedIncl

#check TopComb.MappingCylinder.orbitIncl
/-- info: 'TopComb.MappingCylinder.orbitIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.orbitIncl

#check TopComb.MappingCylinder.orbitBase
/-- info: 'TopComb.MappingCylinder.orbitBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.orbitBase

#check TopComb.MappingCylinder.orbitProj
/-- info: 'TopComb.MappingCylinder.orbitProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.orbitProj

#check TopComb.MappingCylinder.orbitSlideMap
/-- info: 'TopComb.MappingCylinder.orbitSlideMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.orbitSlideMap

#check TopComb.MappingCylinder.orbitSlideMap_mk
/-- info: 'TopComb.MappingCylinder.orbitSlideMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.orbitSlideMap_mk

#check TopComb.MappingCylinder.orbitSlide
/-- info: 'TopComb.MappingCylinder.orbitSlide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.orbitSlide

#check TopComb.MappingCylinder.orbitProj_orbitBase
/-- info: 'TopComb.MappingCylinder.orbitProj_orbitBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.orbitProj_orbitBase

#check TopComb.MappingCylinder.orbitProj_orbitIncl
/-- info: 'TopComb.MappingCylinder.orbitProj_orbitIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.orbitProj_orbitIncl

#check TopComb.MappingCylinder.range_orbitIncl
/-- info: 'TopComb.MappingCylinder.range_orbitIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.range_orbitIncl

#check TopComb.MappingCylinder.preimage_image_orbitIncl
/-- info: 'TopComb.MappingCylinder.preimage_image_orbitIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.preimage_image_orbitIncl

#check TopComb.MappingCylinder.isClosedEmbedding_orbitIncl
/-- info: 'TopComb.MappingCylinder.isClosedEmbedding_orbitIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isClosedEmbedding_orbitIncl

#check TopComb.Cech.smul_range_incl_subset
/-- info: 'TopComb.Cech.smul_range_incl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_range_incl_subset

#check TopComb.Cech.orbitMap_cohomology_of_pSubgroups
/-- info: 'TopComb.Cech.orbitMap_cohomology_of_pSubgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_cohomology_of_pSubgroups

#check TopComb.Cech.orbitMap_cohomology_int_of_pSubgroups
/-- info: 'TopComb.Cech.orbitMap_cohomology_int_of_pSubgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_cohomology_int_of_pSubgroups
