module

import TopComb.PolytopeSections.ChamberCount
import TopComb.PolytopeSections.ChamberIntegrals
import TopComb.PolytopeSections.EdgeExamples
import TopComb.PolytopeSections.FacetNormals
import TopComb.PolytopeSections.HyperplaneSimplexIntegrals
import TopComb.PolytopeSections.MonomialPowers
import TopComb.PolytopeSections.NumberOfTypes
import TopComb.PolytopeSections.ProjectionIntegrals
import TopComb.PolytopeSections.Projections
import TopComb.PolytopeSections.PyramidSections
import TopComb.PolytopeSections.SectionDegrees
import TopComb.PolytopeSections.SectionDimension
import TopComb.PolytopeSections.SectionIntegrals
import TopComb.PolytopeSections.SectionLimits
import TopComb.PolytopeSections.SectionNormalFans
import TopComb.PolytopeSections.SectionSimplices
import TopComb.PolytopeSections.SectionTriangulation
import TopComb.PolytopeSections.SectionTypes
import TopComb.PolytopeSections.SignCount
import TopComb.PolytopeSections.SimplexIntegrals
import TopComb.PolytopeSections.SlicingArrangements
import TopComb.PolytopeSections.SlicingChambers
import TopComb.PolytopeSections.StandardSimplexIntegrals
import TopComb.PolytopeSections.VertexSigns

/-! # Axiom audit: hyperplane sections of polytopes -/

#check @TopComb.PolytopeSections.SameVertexSigns.sectionOrderIso
/--
info: 'TopComb.PolytopeSections.SameVertexSigns.sectionOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.SameVertexSigns.sectionOrderIso

#check @TopComb.PolytopeSections.SameVertexSigns.coe_sectionOrderIso
/--
info: 'TopComb.PolytopeSections.SameVertexSigns.coe_sectionOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.SameVertexSigns.coe_sectionOrderIso

#check @TopComb.PolytopeSections.sameVertexSigns_iff_forall_adj
/--
info: 'TopComb.PolytopeSections.sameVertexSigns_iff_forall_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sameVertexSigns_iff_forall_adj

#check @TopComb.PolytopeSections.sameVertexSigns_iff_forall_isFace
/--
info: 'TopComb.PolytopeSections.sameVertexSigns_iff_forall_isFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sameVertexSigns_iff_forall_isFace

#check @TopComb.PolytopeSections.nonempty_intrinsicInterior_inter_iff
/--
info: 'TopComb.PolytopeSections.nonempty_intrinsicInterior_inter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.nonempty_intrinsicInterior_inter_iff

#check @TopComb.PolytopeSections.triangle_edge_inter_nonempty_iff
/--
info: 'TopComb.PolytopeSections.triangle_edge_inter_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.triangle_edge_inter_nonempty_iff

#check @TopComb.PolytopeSections.isEmpty_faceLattice_triangle_orderIso
/--
info: 'TopComb.PolytopeSections.isEmpty_faceLattice_triangle_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.isEmpty_faceLattice_triangle_orderIso

#check @TopComb.PolytopeSections.square_edge_inter_nonempty_iff
/--
info: 'TopComb.PolytopeSections.square_edge_inter_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.square_edge_inter_nonempty_iff

#check @TopComb.PolytopeSections.sameVertexSigns_square
/--
info: 'TopComb.PolytopeSections.sameVertexSigns_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sameVertexSigns_square

#check @TopComb.PolytopeSections.exists_vertices_square_lt_and_gt
/--
info: 'TopComb.PolytopeSections.exists_vertices_square_lt_and_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_vertices_square_lt_and_gt

#check @TopComb.PolytopeSections.card_sectionType_le_pow_mul
/--
info: 'TopComb.PolytopeSections.card_sectionType_le_pow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.card_sectionType_le_pow_mul

#check @TopComb.PolytopeSections.card_sectionType_le_pow
/--
info: 'TopComb.PolytopeSections.card_sectionType_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.card_sectionType_le_pow

#check @TopComb.PolytopeSections.card_le_of_pairwise_isEmpty_orderIso
/--
info: 'TopComb.PolytopeSections.card_le_of_pairwise_isEmpty_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.card_le_of_pairwise_isEmpty_orderIso

#check @TopComb.PolytopeSections.exists_section_representatives
/--
info: 'TopComb.PolytopeSections.exists_section_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_section_representatives

#check @TopComb.PolytopeSections.exists_isSectionTriangulation
/--
info: 'TopComb.PolytopeSections.exists_isSectionTriangulation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_isSectionTriangulation

#check @TopComb.PolytopeSections.equivalentSections_rotationalChamber
/--
info: 'TopComb.PolytopeSections.equivalentSections_rotationalChamber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.equivalentSections_rotationalChamber

#check @TopComb.PolytopeSections.equivalentSections_translationalChamber
/--
info: 'TopComb.PolytopeSections.equivalentSections_translationalChamber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.equivalentSections_translationalChamber

#check @TopComb.PolytopeSections.equivalentSections_connectedComponentIn_central
/--
info: 'TopComb.PolytopeSections.equivalentSections_connectedComponentIn_central' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.equivalentSections_connectedComponentIn_central

#check @TopComb.PolytopeSections.setIntegral_convexHull_linear_pow
/--
info: 'TopComb.PolytopeSections.setIntegral_convexHull_linear_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.setIntegral_convexHull_linear_pow

#check @TopComb.PolytopeSections.prod_pow_eq_sum_pow_linear
/--
info: 'TopComb.PolytopeSections.prod_pow_eq_sum_pow_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.prod_pow_eq_sum_pow_linear

#check @TopComb.PolytopeSections.exists_sectionIntegral_zero_eq_div
/--
info: 'TopComb.PolytopeSections.exists_sectionIntegral_zero_eq_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_sectionIntegral_zero_eq_div

#check @TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_central
/--
info: 'TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_central' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_central

#check @TopComb.PolytopeSections.continuousWithinAt_sectionIntegral
/--
info: 'TopComb.PolytopeSections.continuousWithinAt_sectionIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.continuousWithinAt_sectionIntegral

#check @TopComb.PolytopeSections.exists_sectionIntegral_eq_div_of_mem_closure
/--
info: 'TopComb.PolytopeSections.exists_sectionIntegral_eq_div_of_mem_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_sectionIntegral_eq_div_of_mem_closure

#check @TopComb.PolytopeSections.equivalentSections_connectedComponentIn_parallel
/--
info: 'TopComb.PolytopeSections.equivalentSections_connectedComponentIn_parallel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.equivalentSections_connectedComponentIn_parallel

#check @TopComb.PolytopeSections.normalFan_section_eq_of_mem_connectedComponentIn
/--
info: 'TopComb.PolytopeSections.normalFan_section_eq_of_mem_connectedComponentIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.normalFan_section_eq_of_mem_connectedComponentIn

#check @TopComb.PolytopeSections.exists_sectionIntegral_eq_polynomial_eval
/--
info: 'TopComb.PolytopeSections.exists_sectionIntegral_eq_polynomial_eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_sectionIntegral_eq_polynomial_eval

#check @TopComb.PolytopeSections.sectionIntegral_eq_eval_of_mem_parallel
/--
info: 'TopComb.PolytopeSections.sectionIntegral_eq_eval_of_mem_parallel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sectionIntegral_eq_eval_of_mem_parallel

#check @TopComb.PolytopeSections.exists_vertices_projection
/--
info: 'TopComb.PolytopeSections.exists_vertices_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_vertices_projection

#check @TopComb.PolytopeSections.exists_polynomial_integral_projection_of_isPreconnected
/--
info: 'TopComb.PolytopeSections.exists_polynomial_integral_projection_of_isPreconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_polynomial_integral_projection_of_isPreconnected

#check @TopComb.PolytopeSections.exists_polynomial_integral_projection
/--
info: 'TopComb.PolytopeSections.exists_polynomial_integral_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_polynomial_integral_projection

#check @TopComb.PolytopeSections.two_mul_add_one_le_degree_bound
/--
info: 'TopComb.PolytopeSections.two_mul_add_one_le_degree_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.two_mul_add_one_le_degree_bound

#check @TopComb.PolytopeSections.range_vertexSigns_eq
/--
info: 'TopComb.PolytopeSections.range_vertexSigns_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.range_vertexSigns_eq

#check @TopComb.PolytopeSections.ncard_cocircuit_hyperplanes_le
/--
info: 'TopComb.PolytopeSections.ncard_cocircuit_hyperplanes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_cocircuit_hyperplanes_le

#check @TopComb.PolytopeSections.card_regions_cocircuitArrangement_le
/--
info: 'TopComb.PolytopeSections.card_regions_cocircuitArrangement_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.card_regions_cocircuitArrangement_le

#check @TopComb.PolytopeSections.ncard_rotationalChambers_le_pow
/--
info: 'TopComb.PolytopeSections.ncard_rotationalChambers_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_rotationalChambers_le_pow

#check @TopComb.PolytopeSections.exists_sectionIntegral_vadd_eq_div
/--
info: 'TopComb.PolytopeSections.exists_sectionIntegral_vadd_eq_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_sectionIntegral_vadd_eq_div

#check @TopComb.PolytopeSections.sectionIntegral_vadd_eq_div_of_mem_rotationalChamber
/--
info: 'TopComb.PolytopeSections.sectionIntegral_vadd_eq_div_of_mem_rotationalChamber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sectionIntegral_vadd_eq_div_of_mem_rotationalChamber

#check @TopComb.PolytopeSections.exists_equiv_strictMono
/--
info: 'TopComb.PolytopeSections.exists_equiv_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_equiv_strictMono

#check @TopComb.PolytopeSections.ncard_sweep_hyperplanes_le
/--
info: 'TopComb.PolytopeSections.ncard_sweep_hyperplanes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_sweep_hyperplanes_le

#check @TopComb.PolytopeSections.card_regions_sweepArrangement_le
/--
info: 'TopComb.PolytopeSections.card_regions_sweepArrangement_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.card_regions_sweepArrangement_le

#check @TopComb.PolytopeSections.ncard_translationalChambers_le_pow
/--
info: 'TopComb.PolytopeSections.ncard_translationalChambers_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_translationalChambers_le_pow

#check @TopComb.PolytopeSections.exists_sectionIntegral_eq_div
/--
info: 'TopComb.PolytopeSections.exists_sectionIntegral_eq_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_sectionIntegral_eq_div

#check @TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_translationalChamber
/--
info: 'TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_translationalChamber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_translationalChamber

#check @TopComb.PolytopeSections.ncard_crossing_add_le
/--
info: 'TopComb.PolytopeSections.ncard_crossing_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_crossing_add_le

#check @TopComb.PolytopeSections.exists_pyramid_section_lt
/--
info: 'TopComb.PolytopeSections.exists_pyramid_section_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_pyramid_section_lt

#check @TopComb.PolytopeSections.vertexSigns_neg
/--
info: 'TopComb.PolytopeSections.vertexSigns_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.vertexSigns_neg

#check @TopComb.PolytopeSections.nonempty_inter_iff
/--
info: 'TopComb.PolytopeSections.nonempty_inter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.nonempty_inter_iff

#check @TopComb.PolytopeSections.hyperplaneSectionOrderIso
/--
info: 'TopComb.PolytopeSections.hyperplaneSectionOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.hyperplaneSectionOrderIso

#check @TopComb.PolytopeSections.SameVertexSigns.nonempty_orderIso
/--
info: 'TopComb.PolytopeSections.SameVertexSigns.nonempty_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.SameVertexSigns.nonempty_orderIso

#check @TopComb.PolytopeSections.SameVertexSigns.nonempty_inter_iff
/--
info: 'TopComb.PolytopeSections.SameVertexSigns.nonempty_inter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.SameVertexSigns.nonempty_inter_iff

#check @TopComb.PolytopeSections.SameVertexSigns.nonempty_intrinsicInterior_inter_iff
/--
info: 'TopComb.PolytopeSections.SameVertexSigns.nonempty_intrinsicInterior_inter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.SameVertexSigns.nonempty_intrinsicInterior_inter_iff

#check @TopComb.PolytopeSections.sameVertexSigns_smul
/--
info: 'TopComb.PolytopeSections.sameVertexSigns_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sameVertexSigns_smul

#check @TopComb.PolytopeSections.exists_vertexSigns_representatives
/--
info: 'TopComb.PolytopeSections.exists_vertexSigns_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_vertexSigns_representatives

#check @TopComb.PolytopeSections.exists_vertexSigns_representatives_pow
/--
info: 'TopComb.PolytopeSections.exists_vertexSigns_representatives_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_vertexSigns_representatives_pow

#check @TopComb.PolytopeSections.finite_sectionType
/--
info: 'TopComb.PolytopeSections.finite_sectionType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.finite_sectionType

#check @TopComb.PolytopeSections.card_sectionType_le
/--
info: 'TopComb.PolytopeSections.card_sectionType_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.card_sectionType_le

#check @TopComb.PolytopeSections.triangle_inter_zero
/--
info: 'TopComb.PolytopeSections.triangle_inter_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.triangle_inter_zero

#check @TopComb.PolytopeSections.triangle_inter_half
/--
info: 'TopComb.PolytopeSections.triangle_inter_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.triangle_inter_half

#check @TopComb.PolytopeSections.not_sameVertexSigns_triangle
/--
info: 'TopComb.PolytopeSections.not_sameVertexSigns_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.not_sameVertexSigns_triangle

#check @TopComb.PolytopeSections.affineDim_section_add_one
/--
info: 'TopComb.PolytopeSections.affineDim_section_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.affineDim_section_add_one

#check @TopComb.PolytopeSections.section_trichotomy
/--
info: 'TopComb.PolytopeSections.section_trichotomy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.section_trichotomy

#check @TopComb.PolytopeSections.mem_sectionSimplices_iff
/--
info: 'TopComb.PolytopeSections.mem_sectionSimplices_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.mem_sectionSimplices_iff

#check @TopComb.PolytopeSections.IsSectionTriangulation.exists_inter_subset
/--
info: 'TopComb.PolytopeSections.IsSectionTriangulation.exists_inter_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.IsSectionTriangulation.exists_inter_subset

#check @TopComb.PolytopeSections.IsSectionTriangulation.affineDim_inter_lt
/--
info: 'TopComb.PolytopeSections.IsSectionTriangulation.affineDim_inter_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.IsSectionTriangulation.affineDim_inter_lt

#check @TopComb.PolytopeSections.setIntegral_cornerSet_one_monomial
/--
info: 'TopComb.PolytopeSections.setIntegral_cornerSet_one_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.setIntegral_cornerSet_one_monomial

#check @TopComb.PolytopeSections.setIntegral_convexHull_inner_pow
/--
info: 'TopComb.PolytopeSections.setIntegral_convexHull_inner_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.setIntegral_convexHull_inner_pow

#check @TopComb.PolytopeSections.setIntegral_convexHull_eval
/--
info: 'TopComb.PolytopeSections.setIntegral_convexHull_eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.setIntegral_convexHull_eval

#check @TopComb.PolytopeSections.setIntegral_convexHull_eq_abs_det
/--
info: 'TopComb.PolytopeSections.setIntegral_convexHull_eq_abs_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.setIntegral_convexHull_eq_abs_det

#check @TopComb.PolytopeSections.isFractionOn_setIntegral
/--
info: 'TopComb.PolytopeSections.isFractionOn_setIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.isFractionOn_setIntegral

#check @TopComb.PolytopeSections.eval_sectionDenominator_pos
/--
info: 'TopComb.PolytopeSections.eval_sectionDenominator_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.eval_sectionDenominator_pos

#check @TopComb.PolytopeSections.totalDegree_sectionDenominator
/--
info: 'TopComb.PolytopeSections.totalDegree_sectionDenominator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.totalDegree_sectionDenominator

#check @TopComb.PolytopeSections.totalDegree_sectionDenominator_le
/--
info: 'TopComb.PolytopeSections.totalDegree_sectionDenominator_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.totalDegree_sectionDenominator_le

#check @TopComb.PolytopeSections.connectedComponentIn_complement_eq_iff
/--
info: 'TopComb.PolytopeSections.connectedComponentIn_complement_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.connectedComponentIn_complement_eq_iff

#check @TopComb.PolytopeSections.shiftedDet_eq_zero_iff
/--
info: 'TopComb.PolytopeSections.shiftedDet_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.shiftedDet_eq_zero_iff

#check @TopComb.PolytopeSections.shiftedDet_eq_zero_of_not_affineIndependent
/--
info: 'TopComb.PolytopeSections.shiftedDet_eq_zero_of_not_affineIndependent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.shiftedDet_eq_zero_of_not_affineIndependent

#check @TopComb.PolytopeSections.signVector_sweepArrangement_eq_iff
/--
info: 'TopComb.PolytopeSections.signVector_sweepArrangement_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.signVector_sweepArrangement_eq_iff

#check @TopComb.PolytopeSections.sign_shiftedDet_eq
/--
info: 'TopComb.PolytopeSections.sign_shiftedDet_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sign_shiftedDet_eq

#check @TopComb.PolytopeSections.nonempty_vadd_inter_iff
/--
info: 'TopComb.PolytopeSections.nonempty_vadd_inter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.nonempty_vadd_inter_iff

#check @TopComb.PolytopeSections.exists_rotational_of_forall_ne
/--
info: 'TopComb.PolytopeSections.exists_rotational_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_rotational_of_forall_ne

#check @TopComb.PolytopeSections.ncard_rotationalChambers_le
/--
info: 'TopComb.PolytopeSections.ncard_rotationalChambers_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_rotationalChambers_le

#check @TopComb.PolytopeSections.ncard_translationalChambers_le
/--
info: 'TopComb.PolytopeSections.ncard_translationalChambers_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_translationalChambers_le

#check @TopComb.PolytopeSections.ncard_open_rotationalChambers_le
/--
info: 'TopComb.PolytopeSections.ncard_open_rotationalChambers_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_open_rotationalChambers_le

#check @TopComb.PolytopeSections.ncard_open_translationalChambers_le
/--
info: 'TopComb.PolytopeSections.ncard_open_translationalChambers_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_open_translationalChambers_le

#check @TopComb.PolytopeSections.ncard_faces_cocircuitArrangement_le
/--
info: 'TopComb.PolytopeSections.ncard_faces_cocircuitArrangement_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_faces_cocircuitArrangement_le

#check @TopComb.PolytopeSections.ncard_faces_sweepArrangement_le
/--
info: 'TopComb.PolytopeSections.ncard_faces_sweepArrangement_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.ncard_faces_sweepArrangement_le

#check @TopComb.PolytopeSections.card_regions_cocircuitArrangement_le_pow
/--
info: 'TopComb.PolytopeSections.card_regions_cocircuitArrangement_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.card_regions_cocircuitArrangement_le_pow

#check @TopComb.PolytopeSections.card_regions_sweepArrangement_le_pow
/--
info: 'TopComb.PolytopeSections.card_regions_sweepArrangement_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.card_regions_sweepArrangement_le_pow

#check @TopComb.PolytopeSections.normalFan_section_eq
/--
info: 'TopComb.PolytopeSections.normalFan_section_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.normalFan_section_eq

#check @TopComb.PolytopeSections.sameFacetSigns_iff_polar
/--
info: 'TopComb.PolytopeSections.sameFacetSigns_iff_polar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.sameFacetSigns_iff_polar

#check @TopComb.PolytopeSections.SameFacetSigns.projectionOrderIso
/--
info: 'TopComb.PolytopeSections.SameFacetSigns.projectionOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.SameFacetSigns.projectionOrderIso

#check @TopComb.PolytopeSections.SameFacetSigns.hyperplaneProj_mem_extremePoints_iff
/--
info: 'TopComb.PolytopeSections.SameFacetSigns.hyperplaneProj_mem_extremePoints_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.SameFacetSigns.hyperplaneProj_mem_extremePoints_iff

#check @TopComb.PolytopeSections.exists_polynomial_integral_projection_of_sameFacetSigns
/--
info: 'TopComb.PolytopeSections.exists_polynomial_integral_projection_of_sameFacetSigns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_polynomial_integral_projection_of_sameFacetSigns

#check @TopComb.PolytopeSections.exists_vector_volume_projection
/--
info: 'TopComb.PolytopeSections.exists_vector_volume_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_vector_volume_projection

#check @TopComb.PolytopeSections.volume_eq_lintegral_section
/--
info: 'TopComb.PolytopeSections.volume_eq_lintegral_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.volume_eq_lintegral_section

#check @TopComb.PolytopeSections.section_mul_width_le_volume
/--
info: 'TopComb.PolytopeSections.section_mul_width_le_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.section_mul_width_le_volume

#check @TopComb.PolytopeSections.volume_pyramid_le
/--
info: 'TopComb.PolytopeSections.volume_pyramid_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.volume_pyramid_le

#check @TopComb.PolytopeSections.pyramid_section_lt
/--
info: 'TopComb.PolytopeSections.pyramid_section_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.pyramid_section_lt
