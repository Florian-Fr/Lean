module

import TopComb.FairDivision.ClosedCover
import TopComb.FairDivision.OpenCover
import TopComb.FairDivision.Sperner
import TopComb.FairDivision.KKM
import TopComb.FairDivision.Pseudomanifold
import TopComb.FairDivision.Bapat
import TopComb.FairDivision.FineTriangulation

/-- info: 'TopComb.FairDivision.simplex_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.simplex_surjective

/-- info: 'TopComb.FairDivision.card_lt_positive_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.card_lt_positive_columns

/-- info: 'TopComb.FairDivision.matching_of_row_col_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.matching_of_row_col_sums

/-- info: 'TopComb.FairDivision.weighted_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.weighted_matching

/-- info: 'TopComb.FairDivision.closed_cover_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.closed_cover_matching

/-- info: 'TopComb.FairDivision.open_cover_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.open_cover_matching

/-- info: 'TopComb.FairDivision.exists_vertexInterpolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_vertexInterpolation

/-- info: 'TopComb.FairDivision.card_face_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.card_face_le

/-- info: 'TopComb.FairDivision.mem_facets_of_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.mem_facets_of_card_eq

/-- info: 'TopComb.FairDivision.weighted_labelingMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.weighted_labelingMap_surjective

/-- info: 'TopComb.FairDivision.sperner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.sperner

/-- info: 'TopComb.FairDivision.simplexFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.simplexFace

/-- info: 'TopComb.FairDivision.IsKKMCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsKKMCover

/-- info: 'TopComb.FairDivision.IsDualKKMCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsDualKKMCover

/-- info: 'TopComb.FairDivision.isKKMCover_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.isKKMCover_iff

/-- info: 'TopComb.FairDivision.free_mem_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.free_mem_demand

/-- info: 'TopComb.FairDivision.exists_perm_of_secretive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_perm_of_secretive

/-- info: 'TopComb.FairDivision.strong_colorful_kkm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.strong_colorful_kkm

/-- info: 'TopComb.FairDivision.strong_dual_colorful_kkm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.strong_dual_colorful_kkm

/-- info: 'TopComb.FairDivision.colorful_kkm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.colorful_kkm

/-- info: 'TopComb.FairDivision.dual_colorful_kkm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.dual_colorful_kkm

/-- info: 'TopComb.FairDivision.exists_face_card_eq_of_supportedIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_face_card_eq_of_supportedIn

/-- info: 'TopComb.FairDivision.encard_incidentFacets_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.encard_incidentFacets_le_two

/-- info: 'TopComb.FairDivision.encard_incidentFacets_le_one_of_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.encard_incidentFacets_le_one_of_coord

/-- info: 'TopComb.FairDivision.exists_coord_eq_zero_of_isBoundaryRidge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_coord_eq_zero_of_isBoundaryRidge

/-- info: 'TopComb.FairDivision.space_facetBoundaryComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.space_facetBoundaryComplex

/-- info: 'TopComb.FairDivision.isWeakPseudomanifold_and_isBoundaryTriangulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.isWeakPseudomanifold_and_isBoundaryTriangulated

/-- info: 'TopComb.FairDivision.toSimplexTriangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.toSimplexTriangulation

/-- info: 'TopComb.FairDivision.odd_ncard_fullyLabeled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.odd_ncard_fullyLabeled

/-- info: 'TopComb.FairDivision.exists_subdivision_mesh_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_subdivision_mesh_le

/-- info: 'TopComb.FairDivision.exists_fine_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_fine_triangulation

/-- info: 'TopComb.FairDivision.sum_powerset_sum_piFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.sum_powerset_sum_piFinset

/-- info: 'TopComb.FairDivision.det_cons_mul_det_cons_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.det_cons_mul_det_cons_neg

/-- info: 'TopComb.FairDivision.sum_sign_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.sum_sign_mul_det

/-- info: 'TopComb.FairDivision.sum_sign_mul_colorDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.sum_sign_mul_colorDet

/-- info: 'TopComb.FairDivision.factorial_le_ncard_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.factorial_le_ncard_colorful

/-- info: 'TopComb.FairDivision.exists_colorful_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_colorful_facet
