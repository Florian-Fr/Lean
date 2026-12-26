import TopComb.HomologyInference.Overview

/-! # Axiom audit: homology inference from samples of sets of positive reach

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/HomologyInference.lean`. -/

#check TopComb.HomologyInference.dist_lineMap_proj
/-- info: 'TopComb.HomologyInference.dist_lineMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.dist_lineMap_proj

#check TopComb.HomologyInference.deformsOnto_of_segment_subset
/-- info: 'TopComb.HomologyInference.deformsOnto_of_segment_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_of_segment_subset

#check TopComb.HomologyInference.deformsOnto_thickening
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening

#check TopComb.HomologyInference.dist_proj_le_of_mem_cthickening
/-- info: 'TopComb.HomologyInference.dist_proj_le_of_mem_cthickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.dist_proj_le_of_mem_cthickening

#check TopComb.HomologyInference.deformsOnto_cthickening
/-- info: 'TopComb.HomologyInference.deformsOnto_cthickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_cthickening

#check TopComb.HomologyInference.exists_homotopyEquiv_inclusion
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_inclusion

#check TopComb.HomologyInference.exists_homotopyEquiv_thickening
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_thickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_thickening

#check TopComb.HomologyInference.exists_homotopyEquiv_cthickening
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_cthickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_cthickening

#check TopComb.HomologyInference.sq_dist_lineMap
/-- info: 'TopComb.HomologyInference.sq_dist_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.sq_dist_lineMap

#check TopComb.HomologyInference.dist_lineMap_le_of_inner_le
/-- info: 'TopComb.HomologyInference.dist_lineMap_le_of_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.dist_lineMap_le_of_inner_le

#check TopComb.HomologyInference.inner_le_of_dist_le
/-- info: 'TopComb.HomologyInference.inner_le_of_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.inner_le_of_dist_le

#check TopComb.HomologyInference.inner_sub_proj_le
/-- info: 'TopComb.HomologyInference.inner_sub_proj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.inner_sub_proj_le

#check TopComb.HomologyInference.dist_lineMap_proj_le
/-- info: 'TopComb.HomologyInference.dist_lineMap_proj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.dist_lineMap_proj_le

#check TopComb.HomologyInference.deformsOnto_iUnion_ball
/-- info: 'TopComb.HomologyInference.deformsOnto_iUnion_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_iUnion_ball

#check TopComb.HomologyInference.deformsOnto_iUnion_closedBall
/-- info: 'TopComb.HomologyInference.deformsOnto_iUnion_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_iUnion_closedBall

#check TopComb.HomologyInference.thickening_subset_thickening_sample
/-- info: 'TopComb.HomologyInference.thickening_subset_thickening_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.thickening_subset_thickening_sample

#check TopComb.HomologyInference.deformsOnto_thickening_sample
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_sample

#check TopComb.HomologyInference.deformsOnto_iUnion_closedBall_sample
/-- info: 'TopComb.HomologyInference.deformsOnto_iUnion_closedBall_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_iUnion_closedBall_sample

#check TopComb.HomologyInference.sq_add_sq_le_of_le
/-- info: 'TopComb.HomologyInference.sq_add_sq_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.sq_add_sq_le_of_le

#check TopComb.HomologyInference.deformsOnto_thickening_sample_of_le
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_sample_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_sample_of_le

#check TopComb.HomologyInference.deformsOnto_thickening_sample_of_le_three_sub_sqrt_eight
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_sample_of_le_three_sub_sqrt_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_sample_of_le_three_sub_sqrt_eight

#check TopComb.HomologyInference.deformsOnto_thickening_of_subset_of_le_four_fifths
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_of_subset_of_le_four_fifths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_of_subset_of_le_four_fifths

#check TopComb.HomologyInference.deformsOnto_thickening_of_subset_of_lt_sqrt
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_of_subset_of_lt_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_of_subset_of_lt_sqrt

#check TopComb.HomologyInference.HasSymmetricTangents
/-- info: 'TopComb.HomologyInference.HasSymmetricTangents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.HasSymmetricTangents

#check TopComb.HomologyInference.dist_lineMap_proj_mul_le
/-- info: 'TopComb.HomologyInference.dist_lineMap_proj_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.dist_lineMap_proj_mul_le

#check TopComb.HomologyInference.exists_mem_posTangentConeAt
/-- info: 'TopComb.HomologyInference.exists_mem_posTangentConeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_mem_posTangentConeAt

#check TopComb.HomologyInference.inner_sub_proj_posTangentConeAt_nonpos
/-- info: 'TopComb.HomologyInference.inner_sub_proj_posTangentConeAt_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.inner_sub_proj_posTangentConeAt_nonpos

#check TopComb.HomologyInference.neg_inner_sub_proj_le
/-- info: 'TopComb.HomologyInference.neg_inner_sub_proj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.neg_inner_sub_proj_le

#check TopComb.HomologyInference.thickening_subset_of_hasSymmetricTangents
/-- info: 'TopComb.HomologyInference.thickening_subset_of_hasSymmetricTangents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.thickening_subset_of_hasSymmetricTangents

#check TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents

#check TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents_of_le
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents_of_le

#check TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents_of_subset
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_of_hasSymmetricTangents_of_subset

#check TopComb.HomologyInference.posTangentConeAt_range_eq
/-- info: 'TopComb.HomologyInference.posTangentConeAt_range_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.posTangentConeAt_range_eq

#check TopComb.HomologyInference.hasSymmetricTangents_range_of_injective
/-- info: 'TopComb.HomologyInference.hasSymmetricTangents_range_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.hasSymmetricTangents_range_of_injective

#check TopComb.HomologyInference.hasSymmetricTangents_range
/-- info: 'TopComb.HomologyInference.hasSymmetricTangents_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.hasSymmetricTangents_range

#check TopComb.HomologyInference.deformsOnto_thickening_range
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_range

#check TopComb.HomologyInference.deformsOnto_thickening_range_of_le
/-- info: 'TopComb.HomologyInference.deformsOnto_thickening_range_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_thickening_range_of_le

#check TopComb.HomologyInference.nonempty_homotopyEquiv_of_range
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_of_range

#check TopComb.HomologyInference.singularHomologyMap_eq_of_homotopic
/-- info: 'TopComb.HomologyInference.singularHomologyMap_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.singularHomologyMap_eq_of_homotopic

#check TopComb.HomologyInference.singularHomologyIso
/-- info: 'TopComb.HomologyInference.singularHomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.singularHomologyIso

#check TopComb.HomologyInference.isIso_singularHomologyMap
/-- info: 'TopComb.HomologyInference.isIso_singularHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isIso_singularHomologyMap

#check TopComb.HomologyInference.nonempty_homotopyEquiv_thickening_nerve
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_thickening_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_thickening_nerve

#check TopComb.HomologyInference.ambientCechComplex_univ_eq_nerve
/-- info: 'TopComb.HomologyInference.ambientCechComplex_univ_eq_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.ambientCechComplex_univ_eq_nerve

#check TopComb.HomologyInference.nonempty_homotopyEquiv_iUnion_closedBall_ambientCechComplex
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_iUnion_closedBall_ambientCechComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_iUnion_closedBall_ambientCechComplex

#check TopComb.HomologyInference.nonempty_homotopyEquiv_nerve_ball_sample
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_nerve_ball_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_nerve_ball_sample

#check TopComb.HomologyInference.nonempty_homotopyEquiv_ambientCechComplex_sample
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_ambientCechComplex_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_ambientCechComplex_sample

#check TopComb.HomologyInference.nonempty_singularHomology_nerve_ball_sample_iso
/-- info: 'TopComb.HomologyInference.nonempty_singularHomology_nerve_ball_sample_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_singularHomology_nerve_ball_sample_iso

#check TopComb.HomologyInference.lineMap_mem_thickening_and_dist_proj_lt
/-- info: 'TopComb.HomologyInference.lineMap_mem_thickening_and_dist_proj_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.lineMap_mem_thickening_and_dist_proj_lt

#check TopComb.HomologyInference.contractibleSpace_iInter_ball_inter
/-- info: 'TopComb.HomologyInference.contractibleSpace_iInter_ball_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.contractibleSpace_iInter_ball_inter

#check TopComb.HomologyInference.nonempty_homotopyEquiv_nerve_ball_inter
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_nerve_ball_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_nerve_ball_inter

#check TopComb.HomologyInference.alphaFiltration
/-- info: 'TopComb.HomologyInference.alphaFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.alphaFiltration

#check TopComb.HomologyInference.mem_alphaFiltration
/-- info: 'TopComb.HomologyInference.mem_alphaFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.mem_alphaFiltration

#check TopComb.HomologyInference.mem_alphaFiltration_iff_sphere
/-- info: 'TopComb.HomologyInference.mem_alphaFiltration_iff_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.mem_alphaFiltration_iff_sphere

#check TopComb.HomologyInference.alphaFiltration_eq_alphaComplex
/-- info: 'TopComb.HomologyInference.alphaFiltration_eq_alphaComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.alphaFiltration_eq_alphaComplex

#check TopComb.HomologyInference.monotone_alphaFiltration
/-- info: 'TopComb.HomologyInference.monotone_alphaFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.monotone_alphaFiltration

#check TopComb.HomologyInference.alphaFiltration_le_nerve
/-- info: 'TopComb.HomologyInference.alphaFiltration_le_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.alphaFiltration_le_nerve

#check TopComb.HomologyInference.alphaFiltration_le_delaunayComplex
/-- info: 'TopComb.HomologyInference.alphaFiltration_le_delaunayComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.alphaFiltration_le_delaunayComplex

#check TopComb.HomologyInference.iUnion_closedBall_inter_voronoiRegion
/-- info: 'TopComb.HomologyInference.iUnion_closedBall_inter_voronoiRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.iUnion_closedBall_inter_voronoiRegion

#check TopComb.HomologyInference.isClosed_voronoiRegion
/-- info: 'TopComb.HomologyInference.isClosed_voronoiRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isClosed_voronoiRegion

#check TopComb.HomologyInference.convex_voronoiRegion
/-- info: 'TopComb.HomologyInference.convex_voronoiRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.convex_voronoiRegion

#check TopComb.HomologyInference.nonempty_homotopyEquiv_iUnion_closedBall_alphaFiltration
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_iUnion_closedBall_alphaFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_iUnion_closedBall_alphaFiltration

#check TopComb.HomologyInference.nonempty_homotopyEquiv_alphaFiltration_sample
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_alphaFiltration_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_alphaFiltration_sample

#check TopComb.HomologyInference.mem_delaunayComplex_iff_subset_cell
/-- info: 'TopComb.HomologyInference.mem_delaunayComplex_iff_subset_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.mem_delaunayComplex_iff_subset_cell

#check TopComb.HomologyInference.card_le_of_mem_delaunayComplex
/-- info: 'TopComb.HomologyInference.card_le_of_mem_delaunayComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.card_le_of_mem_delaunayComplex

#check TopComb.HomologyInference.mem_delaunayComplex_iff_mem_cells
/-- info: 'TopComb.HomologyInference.mem_delaunayComplex_iff_mem_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.mem_delaunayComplex_iff_mem_cells

#check TopComb.HomologyInference.convexHull_inter_convexHull
/-- info: 'TopComb.HomologyInference.convexHull_inter_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.convexHull_inter_convexHull

#check TopComb.HomologyInference.measureReal_forall_notMem
/-- info: 'TopComb.HomologyInference.measureReal_forall_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.measureReal_forall_notMem

#check TopComb.HomologyInference.measureReal_exists_forall_lt_dist_le
/-- info: 'TopComb.HomologyInference.measureReal_exists_forall_lt_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.measureReal_exists_forall_lt_dist_le

#check TopComb.HomologyInference.exists_finset_card_le_inv
/-- info: 'TopComb.HomologyInference.exists_finset_card_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_finset_card_le_inv

#check TopComb.HomologyInference.measureReal_exists_forall_lt_dist_le_exp
/-- info: 'TopComb.HomologyInference.measureReal_exists_forall_lt_dist_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.measureReal_exists_forall_lt_dist_le_exp

#check TopComb.HomologyInference.one_sub_le_measureReal_forall_exists_dist_le
/-- info: 'TopComb.HomologyInference.one_sub_le_measureReal_forall_exists_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.one_sub_le_measureReal_forall_exists_dist_le

#check TopComb.HomologyInference.ae_eventually_forall_exists_dist_le
/-- info: 'TopComb.HomologyInference.ae_eventually_forall_exists_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.ae_eventually_forall_exists_dist_le

#check TopComb.HomologyInference.one_sub_le_measureReal_of_forall
/-- info: 'TopComb.HomologyInference.one_sub_le_measureReal_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.one_sub_le_measureReal_of_forall

#check TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto
/-- info: 'TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto

#check TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto_of_noise
/-- info: 'TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto_of_noise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto_of_noise

#check TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto_range
/-- info: 'TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto_range

#check TopComb.HomologyInference.iIndepFun_eval_and_hasLaw
/-- info: 'TopComb.HomologyInference.iIndepFun_eval_and_hasLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.iIndepFun_eval_and_hasLaw

#check TopComb.HomologyInference.mem_vertexSet_nerve
/-- info: 'TopComb.HomologyInference.mem_vertexSet_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.mem_vertexSet_nerve

#check TopComb.HomologyInference.restrictedCover
/-- info: 'TopComb.HomologyInference.restrictedCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.restrictedCover

#check TopComb.HomologyInference.restrictedCover_nonempty
/-- info: 'TopComb.HomologyInference.restrictedCover_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.restrictedCover_nonempty

#check TopComb.HomologyInference.iUnion_restrictedCover
/-- info: 'TopComb.HomologyInference.iUnion_restrictedCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.iUnion_restrictedCover

#check TopComb.HomologyInference.image_iInter_restrictedCover
/-- info: 'TopComb.HomologyInference.image_iInter_restrictedCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.image_iInter_restrictedCover

#check TopComb.HomologyInference.nerve_restrictedCover
/-- info: 'TopComb.HomologyInference.nerve_restrictedCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nerve_restrictedCover

#check TopComb.HomologyInference.nerveVertexMap
/-- info: 'TopComb.HomologyInference.nerveVertexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nerveVertexMap

#check TopComb.HomologyInference.exists_homotopyEquiv_realizationMap_of_eq
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_realizationMap_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_realizationMap_of_eq

#check TopComb.HomologyInference.exists_homotopyEquiv_onVerticesMap_id
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_onVerticesMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_onVerticesMap_id

#check TopComb.HomologyInference.CoverColimit
/-- info: 'TopComb.HomologyInference.CoverColimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.CoverColimit

#check TopComb.HomologyInference.colimitToSpace
/-- info: 'TopComb.HomologyInference.colimitToSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.colimitToSpace

#check TopComb.HomologyInference.colimitToNerve
/-- info: 'TopComb.HomologyInference.colimitToNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.colimitToNerve

#check TopComb.HomologyInference.subset_of_iUnion_eq
/-- info: 'TopComb.HomologyInference.subset_of_iUnion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.subset_of_iUnion_eq

#check TopComb.HomologyInference.coverInclusion
/-- info: 'TopComb.HomologyInference.coverInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.coverInclusion

#check TopComb.HomologyInference.inclusionCoverMorphism
/-- info: 'TopComb.HomologyInference.inclusionCoverMorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.inclusionCoverMorphism

#check TopComb.HomologyInference.colimitMap
/-- info: 'TopComb.HomologyInference.colimitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.colimitMap

#check TopComb.HomologyInference.colimitToSpace_comp_colimitMap
/-- info: 'TopComb.HomologyInference.colimitToSpace_comp_colimitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.colimitToSpace_comp_colimitMap

#check TopComb.HomologyInference.image_id_mem_nerve
/-- info: 'TopComb.HomologyInference.image_id_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.image_id_mem_nerve

#check TopComb.HomologyInference.colimitToNerve_comp_colimitMap
/-- info: 'TopComb.HomologyInference.colimitToNerve_comp_colimitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.colimitToNerve_comp_colimitMap

#check TopComb.HomologyInference.IsNerveCover
/-- info: 'TopComb.HomologyInference.IsNerveCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.IsNerveCover

#check TopComb.HomologyInference.exists_homotopyEquiv_colimitToNerve
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_colimitToNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_colimitToNerve

#check TopComb.HomologyInference.exists_homotopyEquiv_inclusion_iff
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_inclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_inclusion_iff

#check TopComb.HomologyInference.isNerveCover_of_isOpen_of_convex
/-- info: 'TopComb.HomologyInference.isNerveCover_of_isOpen_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isNerveCover_of_isOpen_of_convex

#check TopComb.HomologyInference.exists_homotopyEquiv_of_comp_of_leftInverse
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_of_comp_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_of_comp_of_leftInverse

#check TopComb.HomologyInference.isNerveCover_of_isCompact_of_convex
/-- info: 'TopComb.HomologyInference.isNerveCover_of_isCompact_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isNerveCover_of_isCompact_of_convex

#check TopComb.HomologyInference.filteredSet
/-- info: 'TopComb.HomologyInference.filteredSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.filteredSet

#check TopComb.HomologyInference.monotone_nerve
/-- info: 'TopComb.HomologyInference.monotone_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.monotone_nerve

#check TopComb.HomologyInference.comp_inv_comp_eq
/-- info: 'TopComb.HomologyInference.comp_inv_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.comp_inv_comp_eq

#check TopComb.HomologyInference.nerveHomologyIso
/-- info: 'TopComb.HomologyInference.nerveHomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nerveHomologyIso

#check TopComb.HomologyInference.nerveHomologyIso_naturality
/-- info: 'TopComb.HomologyInference.nerveHomologyIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nerveHomologyIso_naturality

#check TopComb.HomologyInference.persistentNerveIso
/-- info: 'TopComb.HomologyInference.persistentNerveIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.persistentNerveIso

#check TopComb.HomologyInference.monotone_iUnion_closedBall
/-- info: 'TopComb.HomologyInference.monotone_iUnion_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.monotone_iUnion_closedBall

#check TopComb.HomologyInference.offsetFiltration
/-- info: 'TopComb.HomologyInference.offsetFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.offsetFiltration

#check TopComb.HomologyInference.offsetHomology
/-- info: 'TopComb.HomologyInference.offsetHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.offsetHomology

#check TopComb.HomologyInference.persistentHomologyIsoOfEq
/-- info: 'TopComb.HomologyInference.persistentHomologyIsoOfEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.persistentHomologyIsoOfEq

#check TopComb.HomologyInference.isNerveCover_closedBall
/-- info: 'TopComb.HomologyInference.isNerveCover_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isNerveCover_closedBall

#check TopComb.HomologyInference.offsetNerveIso
/-- info: 'TopComb.HomologyInference.offsetNerveIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.offsetNerveIso

#check TopComb.HomologyInference.offsetCechIso
/-- info: 'TopComb.HomologyInference.offsetCechIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.offsetCechIso

#check TopComb.HomologyInference.isNerveCover_closedBall_inter_voronoiRegion
/-- info: 'TopComb.HomologyInference.isNerveCover_closedBall_inter_voronoiRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isNerveCover_closedBall_inter_voronoiRegion

#check TopComb.HomologyInference.exists_homotopyEquiv_alphaFiltration_inclusion
/-- info: 'TopComb.HomologyInference.exists_homotopyEquiv_alphaFiltration_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_homotopyEquiv_alphaFiltration_inclusion

#check TopComb.HomologyInference.offsetAlphaIso
/-- info: 'TopComb.HomologyInference.offsetAlphaIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.offsetAlphaIso

#check TopComb.HomologyInference.infDist_le_iff_mem_iUnion_closedBall
/-- info: 'TopComb.HomologyInference.infDist_le_iff_mem_iUnion_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.infDist_le_iff_mem_iUnion_closedBall

#check TopComb.HomologyInference.sublevelOffsetIso
/-- info: 'TopComb.HomologyInference.sublevelOffsetIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.sublevelOffsetIso

#check TopComb.HomologyInference.exists_barcode_equiv
/-- info: 'TopComb.HomologyInference.exists_barcode_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_barcode_equiv

#check TopComb.HomologyInference.bottleneckDist_alphaFiltration_le
/-- info: 'TopComb.HomologyInference.bottleneckDist_alphaFiltration_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.bottleneckDist_alphaFiltration_le

#check TopComb.HomologyInference.bottleneckDist_infDist_ambientCech_le
/-- info: 'TopComb.HomologyInference.bottleneckDist_infDist_ambientCech_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.bottleneckDist_infDist_ambientCech_le

#check TopComb.HomologyInference.epi_and_mono_of_isIso_comp
/-- info: 'TopComb.HomologyInference.epi_and_mono_of_isIso_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.epi_and_mono_of_isIso_comp

#check TopComb.HomologyInference.isoImage
/-- info: 'TopComb.HomologyInference.isoImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isoImage

#check TopComb.HomologyInference.finrank_range_eq_of_epi_mono
/-- info: 'TopComb.HomologyInference.finrank_range_eq_of_epi_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.finrank_range_eq_of_epi_mono

#check TopComb.HomologyInference.inclusionHomologyMap
/-- info: 'TopComb.HomologyInference.inclusionHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.inclusionHomologyMap

#check TopComb.HomologyInference.inclusionHomologyMap_comp
/-- info: 'TopComb.HomologyInference.inclusionHomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.inclusionHomologyMap_comp

#check TopComb.HomologyInference.isIso_inclusionHomologyMap
/-- info: 'TopComb.HomologyInference.isIso_inclusionHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isIso_inclusionHomologyMap

#check TopComb.HomologyInference.image_id_mem_of_subcomplex
/-- info: 'TopComb.HomologyInference.image_id_mem_of_subcomplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.image_id_mem_of_subcomplex

#check TopComb.HomologyInference.complexHomologyMap
/-- info: 'TopComb.HomologyInference.complexHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.complexHomologyMap

#check TopComb.HomologyInference.complexHomologyMap_comp
/-- info: 'TopComb.HomologyInference.complexHomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.complexHomologyMap_comp

#check TopComb.HomologyInference.iUnion_closedBall_subset_cthickening
/-- info: 'TopComb.HomologyInference.iUnion_closedBall_subset_cthickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.iUnion_closedBall_subset_cthickening

#check TopComb.HomologyInference.cthickening_subset_iUnion_closedBall
/-- info: 'TopComb.HomologyInference.cthickening_subset_iUnion_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.cthickening_subset_iUnion_closedBall

#check TopComb.HomologyInference.isIso_inclusionHomologyMap_cthickening
/-- info: 'TopComb.HomologyInference.isIso_inclusionHomologyMap_cthickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.isIso_inclusionHomologyMap_cthickening

#check TopComb.HomologyInference.exists_epi_mono_of_offsets
/-- info: 'TopComb.HomologyInference.exists_epi_mono_of_offsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_epi_mono_of_offsets

#check TopComb.HomologyInference.exists_epi_mono_offset
/-- info: 'TopComb.HomologyInference.exists_epi_mono_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_epi_mono_offset

#check TopComb.HomologyInference.nerve_closedBall_mono
/-- info: 'TopComb.HomologyInference.nerve_closedBall_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nerve_closedBall_mono

#check TopComb.HomologyInference.nerveHomologyIso_comp_complexHomologyMap
/-- info: 'TopComb.HomologyInference.nerveHomologyIso_comp_complexHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nerveHomologyIso_comp_complexHomologyMap

#check TopComb.HomologyInference.exists_epi_mono_of_le_nerve
/-- info: 'TopComb.HomologyInference.exists_epi_mono_of_le_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_epi_mono_of_le_nerve

#check TopComb.HomologyInference.exists_epi_mono_cech
/-- info: 'TopComb.HomologyInference.exists_epi_mono_cech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_epi_mono_cech

#check TopComb.HomologyInference.nerve_closedBall_le_ripsComplex
/-- info: 'TopComb.HomologyInference.nerve_closedBall_le_ripsComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nerve_closedBall_le_ripsComplex

#check TopComb.HomologyInference.ripsComplex_le_nerve_closedBall
/-- info: 'TopComb.HomologyInference.ripsComplex_le_nerve_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.ripsComplex_le_nerve_closedBall

#check TopComb.HomologyInference.exists_epi_mono_rips
/-- info: 'TopComb.HomologyInference.exists_epi_mono_rips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_epi_mono_rips

#check TopComb.HomologyInference.exists_epi_mono_rips_of_hausdorff
/-- info: 'TopComb.HomologyInference.exists_epi_mono_rips_of_hausdorff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.exists_epi_mono_rips_of_hausdorff

#check TopComb.HomologyInference.hasReachAtLeast_sphere
/-- info: 'TopComb.HomologyInference.hasReachAtLeast_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.hasReachAtLeast_sphere

#check TopComb.HomologyInference.inv_sqrt_two_condition
/-- info: 'TopComb.HomologyInference.inv_sqrt_two_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.inv_sqrt_two_condition

#check TopComb.HomologyInference.deformsOnto_unitSphere
/-- info: 'TopComb.HomologyInference.deformsOnto_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.deformsOnto_unitSphere

#check TopComb.HomologyInference.nonempty_homotopyEquiv_cech_unitSphere
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_cech_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_cech_unitSphere

#check TopComb.HomologyInference.nonempty_homotopyEquiv_alpha_unitSphere
/-- info: 'TopComb.HomologyInference.nonempty_homotopyEquiv_alpha_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyInference.nonempty_homotopyEquiv_alpha_unitSphere
