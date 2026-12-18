import TopComb.Dimension.NerveMap

/-! # Axiom audit of the library: refinements of order at most `n + 1` and nerve maps

Prints the locally finite open shrinkings of order at most `n + 1` of open covers of paracompact
Hausdorff spaces of covering dimension at most `n` (`Dimension/Refinement.lean`), the continuity
criteria for maps into weak realizations and the straight-line homotopy
(`Simplicial/StraightLine.lean`), the nerve of a partition of unity with its barycentric map and
the simplicial maps defined by open stars (`Nerve/PartitionNerve.lean`), and the nerve maps of
spaces of dimension at most `n` (`Dimension/NerveMap.lean`), used for Lemma II.9.1 of G. E. Bredon,
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/DimensionNerve.lean`. The file imports only the module
of the results it checks, not the root `TopComb`. -/

-- Dimension/Refinement.lean

#check TopComb.CoveringDimLE.exists_locallyFinite_shrinking

/-- info: 'TopComb.CoveringDimLE.exists_locallyFinite_shrinking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoveringDimLE.exists_locallyFinite_shrinking

#check TopComb.HasCoveringDimLE.exists_locallyFinite_shrinking

/-- info: 'TopComb.HasCoveringDimLE.exists_locallyFinite_shrinking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCoveringDimLE.exists_locallyFinite_shrinking

-- Simplicial/StraightLine.lean

#check TopComb.Simplicial.continuous_realization_of_eventually_support_subset

/-- info: 'TopComb.Simplicial.continuous_realization_of_eventually_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.continuous_realization_of_eventually_support_subset

#check TopComb.Simplicial.continuous_realization_of_finite_faces

/-- info: 'TopComb.Simplicial.continuous_realization_of_finite_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.continuous_realization_of_finite_faces

#check TopComb.Simplicial.exists_finset_support_subset_of_finite_faces

/-- info: 'TopComb.Simplicial.exists_finset_support_subset_of_finite_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.exists_finset_support_subset_of_finite_faces

#check TopComb.Simplicial.eventually_support_subset_of_continuous

/-- info: 'TopComb.Simplicial.eventually_support_subset_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.eventually_support_subset_of_continuous

#check TopComb.Simplicial.mem_of_subset_support

/-- info: 'TopComb.Simplicial.mem_of_subset_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.mem_of_subset_support

#check TopComb.Simplicial.mem_of_mem_openStarRealization

/-- info: 'TopComb.Simplicial.mem_of_mem_openStarRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.mem_of_mem_openStarRealization

#check TopComb.Simplicial.mem_convexHull_of_support_subset

/-- info: 'TopComb.Simplicial.mem_convexHull_of_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.mem_convexHull_of_support_subset

#check TopComb.Simplicial.mem_range_faceInclusion_iff

/-- info: 'TopComb.Simplicial.mem_range_faceInclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.mem_range_faceInclusion_iff

#check TopComb.Simplicial.realizationSegment

/-- info: 'TopComb.Simplicial.realizationSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.realizationSegment

#check TopComb.Simplicial.realizationSegment_apply

/-- info: 'TopComb.Simplicial.realizationSegment_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.realizationSegment_apply

#check TopComb.Simplicial.support_realizationSegment_subset

/-- info: 'TopComb.Simplicial.support_realizationSegment_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.support_realizationSegment_subset

#check TopComb.Simplicial.realizationSegment_zero

/-- info: 'TopComb.Simplicial.realizationSegment_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.realizationSegment_zero

#check TopComb.Simplicial.realizationSegment_one

/-- info: 'TopComb.Simplicial.realizationSegment_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.realizationSegment_one

#check TopComb.Simplicial.realizationSegment_self

/-- info: 'TopComb.Simplicial.realizationSegment_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.realizationSegment_self

#check TopComb.Simplicial.straightLineHomotopy

/-- info: 'TopComb.Simplicial.straightLineHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.straightLineHomotopy

#check TopComb.Simplicial.straightLineHomotopy_apply

/-- info: 'TopComb.Simplicial.straightLineHomotopy_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.straightLineHomotopy_apply

#check TopComb.Simplicial.homotopicRel_of_finite_faces

/-- info: 'TopComb.Simplicial.homotopicRel_of_finite_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.homotopicRel_of_finite_faces

#check TopComb.Simplicial.homotopicRel_of_weaklyLocallyCompactSpace

/-- info: 'TopComb.Simplicial.homotopicRel_of_weaklyLocallyCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.homotopicRel_of_weaklyLocallyCompactSpace

-- Nerve/PartitionNerve.lean

#check TopComb.Nerve.partitionNerveOn

/-- info: 'TopComb.Nerve.partitionNerveOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionNerveOn

#check TopComb.Nerve.partitionNerve

/-- info: 'TopComb.Nerve.partitionNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionNerve

#check TopComb.Nerve.mem_partitionNerveOn_iff

/-- info: 'TopComb.Nerve.mem_partitionNerveOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_partitionNerveOn_iff

#check TopComb.Nerve.finsupport_mem_partitionNerveOn

/-- info: 'TopComb.Nerve.finsupport_mem_partitionNerveOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.finsupport_mem_partitionNerveOn

#check TopComb.Nerve.partitionNerveOn_mono

/-- info: 'TopComb.Nerve.partitionNerveOn_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionNerveOn_mono

#check TopComb.Nerve.exists_subset_finsupport_of_mem_partitionNerveOn

/-- info: 'TopComb.Nerve.exists_subset_finsupport_of_mem_partitionNerveOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_subset_finsupport_of_mem_partitionNerveOn

#check TopComb.Nerve.dimension_partitionNerveOn_le

/-- info: 'TopComb.Nerve.dimension_partitionNerveOn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.dimension_partitionNerveOn_le

#check TopComb.Nerve.mem_of_isSubordinate

/-- info: 'TopComb.Nerve.mem_of_isSubordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_of_isSubordinate

#check TopComb.Nerve.card_finsupport_le_of_isSubordinate

/-- info: 'TopComb.Nerve.card_finsupport_le_of_isSubordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.card_finsupport_le_of_isSubordinate

#check TopComb.Nerve.dimension_partitionNerveOn_le_of_isSubordinate

/-- info: 'TopComb.Nerve.dimension_partitionNerveOn_le_of_isSubordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.dimension_partitionNerveOn_le_of_isSubordinate

#check TopComb.Nerve.partitionCoords

/-- info: 'TopComb.Nerve.partitionCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionCoords

#check TopComb.Nerve.partitionCoords_apply

/-- info: 'TopComb.Nerve.partitionCoords_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionCoords_apply

#check TopComb.Nerve.support_partitionCoords

/-- info: 'TopComb.Nerve.support_partitionCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.support_partitionCoords

#check TopComb.Nerve.sum_partitionCoords

/-- info: 'TopComb.Nerve.sum_partitionCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.sum_partitionCoords

#check TopComb.Nerve.partitionPoint

/-- info: 'TopComb.Nerve.partitionPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionPoint

#check TopComb.Nerve.partitionNerveMapOn

/-- info: 'TopComb.Nerve.partitionNerveMapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionNerveMapOn

#check TopComb.Nerve.partitionNerveMap

/-- info: 'TopComb.Nerve.partitionNerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionNerveMap

#check TopComb.Nerve.partitionNerveMapOn_apply

/-- info: 'TopComb.Nerve.partitionNerveMapOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionNerveMapOn_apply

#check TopComb.Nerve.partitionNerveMap_apply

/-- info: 'TopComb.Nerve.partitionNerveMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionNerveMap_apply

#check TopComb.Nerve.support_partitionNerveMapOn

/-- info: 'TopComb.Nerve.support_partitionNerveMapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.support_partitionNerveMapOn

#check TopComb.Nerve.support_partitionNerveMap

/-- info: 'TopComb.Nerve.support_partitionNerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.support_partitionNerveMap

#check TopComb.Nerve.partitionNerveMapOn_mem_range_faceInclusion

/-- info: 'TopComb.Nerve.partitionNerveMapOn_mem_range_faceInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.partitionNerveMapOn_mem_range_faceInclusion

#check TopComb.Nerve.preimage_partitionNerveMap_openStarRealization

/-- info: 'TopComb.Nerve.preimage_partitionNerveMap_openStarRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.preimage_partitionNerveMap_openStarRealization

#check TopComb.Nerve.preimage_openStarRealization_subset

/-- info: 'TopComb.Nerve.preimage_openStarRealization_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.preimage_openStarRealization_subset

#check TopComb.Nerve.mem_of_partitionNerveMap_ne_zero

/-- info: 'TopComb.Nerve.mem_of_partitionNerveMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_of_partitionNerveMap_ne_zero

#check TopComb.Nerve.realizationMap_partitionNerveMapOn

/-- info: 'TopComb.Nerve.realizationMap_partitionNerveMapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.realizationMap_partitionNerveMapOn

#check TopComb.Nerve.realizationMap_partitionNerveMapOn_univ

/-- info: 'TopComb.Nerve.realizationMap_partitionNerveMapOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.realizationMap_partitionNerveMapOn_univ

#check TopComb.Nerve.vertexSimplicialMap

/-- info: 'TopComb.Nerve.vertexSimplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.vertexSimplicialMap

#check TopComb.Nerve.vertexSimplicialMap_apply

/-- info: 'TopComb.Nerve.vertexSimplicialMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.vertexSimplicialMap_apply

#check TopComb.Nerve.support_vertexSimplicialMap_subset

/-- info: 'TopComb.Nerve.support_vertexSimplicialMap_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.support_vertexSimplicialMap_subset

#check TopComb.Nerve.vertexSimplicialMapHomotopy

/-- info: 'TopComb.Nerve.vertexSimplicialMapHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.vertexSimplicialMapHomotopy

#check TopComb.Nerve.vertexSimplicialMapHomotopy_apply

/-- info: 'TopComb.Nerve.vertexSimplicialMapHomotopy_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.vertexSimplicialMapHomotopy_apply

#check TopComb.Nerve.homotopic_vertexSimplicialMap

/-- info: 'TopComb.Nerve.homotopic_vertexSimplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.homotopic_vertexSimplicialMap

-- Dimension/NerveMap.lean

#check TopComb.exists_partitionOfUnity_card_finsupport_le

/-- info: 'TopComb.exists_partitionOfUnity_card_finsupport_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partitionOfUnity_card_finsupport_le

#check TopComb.exists_partitionOfUnity_nerve_dimension_le

/-- info: 'TopComb.exists_partitionOfUnity_nerve_dimension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partitionOfUnity_nerve_dimension_le

#check TopComb.exists_partitionOfUnity_homotopic_vertexSimplicialMap

/-- info: 'TopComb.exists_partitionOfUnity_homotopic_vertexSimplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partitionOfUnity_homotopic_vertexSimplicialMap
