module

import TopComb.HyperplaneSections.ConnectivityGaps
import TopComb.HyperplaneSections.CubeSections
import TopComb.HyperplaneSections.CubeTable
import TopComb.HyperplaneSections.Cyclic
import TopComb.HyperplaneSections.PosetWidth
import TopComb.HyperplaneSections.SlicingPoset
import TopComb.HyperplaneSections.StackedCube

/-! # Axiom audit: numbers of vertices of hyperplane sections of polytopes -/

#check @TopComb.HyperplaneSections.ncard_extremePoints_section
/--
info: 'TopComb.HyperplaneSections.ncard_extremePoints_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.ncard_extremePoints_section

#check @TopComb.HyperplaneSections.exists_section_disjoint_extremePoints
/--
info: 'TopComb.HyperplaneSections.exists_section_disjoint_extremePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.exists_section_disjoint_extremePoints

#check @TopComb.HyperplaneSections.exists_adj_gt
/--
info: 'TopComb.HyperplaneSections.exists_adj_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.exists_adj_gt

#check @TopComb.HyperplaneSections.connected_induce_gt
/--
info: 'TopComb.HyperplaneSections.connected_induce_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.connected_induce_gt

#check @TopComb.HyperplaneSections.ncard_extremePoints_section_le
/--
info: 'TopComb.HyperplaneSections.ncard_extremePoints_section_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.ncard_extremePoints_section_le

#check @TopComb.HyperplaneSections.ncard_extremePoints_section_le_of_three
/--
info: 'TopComb.HyperplaneSections.ncard_extremePoints_section_le_of_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.ncard_extremePoints_section_le_of_three

#check @TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope
/--
info: 'TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope

#check @TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope_three
/--
info: 'TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope_three

#check @TopComb.HyperplaneSections.isGreatest_section_three
/--
info: 'TopComb.HyperplaneSections.isGreatest_section_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.isGreatest_section_three

#check @TopComb.HyperplaneSections.isGreatest_section_of_four_le
/--
info: 'TopComb.HyperplaneSections.isGreatest_section_of_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.isGreatest_section_of_four_le

#check @TopComb.HyperplaneSections.maxSectionVertices_le_cyclicPolytope
/--
info: 'TopComb.HyperplaneSections.maxSectionVertices_le_cyclicPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.maxSectionVertices_le_cyclicPolytope

#check @TopComb.HyperplaneSections.isMaxAntichain_slice
/--
info: 'TopComb.HyperplaneSections.isMaxAntichain_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.isMaxAntichain_slice

#check @TopComb.HyperplaneSections.ncard_slice
/--
info: 'TopComb.HyperplaneSections.ncard_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.ncard_slice

#check @TopComb.HyperplaneSections.exists_partialOrder_isMaxAntichain
/--
info: 'TopComb.HyperplaneSections.exists_partialOrder_isMaxAntichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.exists_partialOrder_isMaxAntichain

#check @TopComb.HyperplaneSections.exists_vertex_lt_edge
/--
info: 'TopComb.HyperplaneSections.exists_vertex_lt_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.exists_vertex_lt_edge

#check @TopComb.HyperplaneSections.mem_sectionGaps_of_isVertexConnected
/--
info: 'TopComb.HyperplaneSections.mem_sectionGaps_of_isVertexConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.mem_sectionGaps_of_isVertexConnected

#check @TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff
/--
info: 'TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff

#check @TopComb.HyperplaneSections.isGreatest_sectionVertexNumbers_cube
/--
info: 'TopComb.HyperplaneSections.isGreatest_sectionVertexNumbers_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.isGreatest_sectionVertexNumbers_cube

#check @TopComb.HyperplaneSections.le_cubeCut_of_four_le
/--
info: 'TopComb.HyperplaneSections.le_cubeCut_of_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.le_cubeCut_of_four_le

#check @TopComb.HyperplaneSections.exists_cubeCut_dimension_four
/--
info: 'TopComb.HyperplaneSections.exists_cubeCut_dimension_four' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.exists_cubeCut_dimension_four

#check @TopComb.HyperplaneSections.exists_cubeCut_dimension_five
/--
info: 'TopComb.HyperplaneSections.exists_cubeCut_dimension_five' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.exists_cubeCut_dimension_five

#check @TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff_of_le
/--
info: 'TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff_of_le

#check @TopComb.HyperplaneSections.sectionGaps_cube_inter_Iic
/--
info: 'TopComb.HyperplaneSections.sectionGaps_cube_inter_Iic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionGaps_cube_inter_Iic

#check @TopComb.HyperplaneSections.mem_sectionGaps_cube_of_even
/--
info: 'TopComb.HyperplaneSections.mem_sectionGaps_cube_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.mem_sectionGaps_cube_of_even

#check @TopComb.HyperplaneSections.sectionVertexNumbers_cube_two
/--
info: 'TopComb.HyperplaneSections.sectionVertexNumbers_cube_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionVertexNumbers_cube_two

#check @TopComb.HyperplaneSections.sectionVertexNumbers_cube_three
/--
info: 'TopComb.HyperplaneSections.sectionVertexNumbers_cube_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionVertexNumbers_cube_three

#check @TopComb.HyperplaneSections.sectionVertexNumbers_cube_four
/--
info: 'TopComb.HyperplaneSections.sectionVertexNumbers_cube_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionVertexNumbers_cube_four

#check @TopComb.HyperplaneSections.sectionVertexNumbers_cube_five
/--
info: 'TopComb.HyperplaneSections.sectionVertexNumbers_cube_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionVertexNumbers_cube_five

#check @TopComb.HyperplaneSections.sectionVertexNumbers_cube_six
/--
info: 'TopComb.HyperplaneSections.sectionVertexNumbers_cube_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionVertexNumbers_cube_six

#check @TopComb.HyperplaneSections.sectionVertexNumbers_cube_seven
/--
info: 'TopComb.HyperplaneSections.sectionVertexNumbers_cube_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.sectionVertexNumbers_cube_seven

#check @TopComb.HyperplaneSections.isFace_pyramid_iff
/--
info: 'TopComb.HyperplaneSections.isFace_pyramid_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.isFace_pyramid_iff

#check @TopComb.HyperplaneSections.exists_isAllFacetsStacking
/--
info: 'TopComb.HyperplaneSections.exists_isAllFacetsStacking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.exists_isAllFacetsStacking

#check @TopComb.HyperplaneSections.IsFacetStacking.isFace_iff
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.isFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.isFace_iff

#check @TopComb.HyperplaneSections.IsFacetStacking.extremePoints_eq
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.extremePoints_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.extremePoints_eq

#check @TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_iff
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_iff

#check @TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_apex_iff
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_apex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_apex_iff

#check @TopComb.HyperplaneSections.IsFacetStacking.isSimplicial
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.isSimplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.isSimplicial

#check @TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_add_le
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_add_le

#check @TopComb.HyperplaneSections.IsFacetStacking.crossings_eq
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.crossings_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.crossings_eq

#check @TopComb.HyperplaneSections.IsFacetStacking.exists_of_not_separated
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.exists_of_not_separated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.exists_of_not_separated

#check @TopComb.HyperplaneSections.two_le_ncard_crossedFacets
/--
info: 'TopComb.HyperplaneSections.two_le_ncard_crossedFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.two_le_ncard_crossedFacets

#check @TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_trichotomy
/--
info: 'TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_trichotomy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_trichotomy

#check @TopComb.HyperplaneSections.IsAllFacetsStacking.not_isVertexConnected
/--
info: 'TopComb.HyperplaneSections.IsAllFacetsStacking.not_isVertexConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsAllFacetsStacking.not_isVertexConnected

#check @TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps
/--
info: 'TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps

#check @TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps_of_isSimplex
/--
info: 'TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps_of_isSimplex' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps_of_isSimplex

#check @TopComb.HyperplaneSections.exists_mem_sectionGaps_not_isVertexConnected
/--
info: 'TopComb.HyperplaneSections.exists_mem_sectionGaps_not_isVertexConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.exists_mem_sectionGaps_not_isVertexConnected

#check @TopComb.HyperplaneSections.infinite_ncard_extremePoints_of_mem_sectionGaps
/--
info: 'TopComb.HyperplaneSections.infinite_ncard_extremePoints_of_mem_sectionGaps' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.infinite_ncard_extremePoints_of_mem_sectionGaps

#check @TopComb.HyperplaneSections.infinite_ncard_extremePoints_three
/--
info: 'TopComb.HyperplaneSections.infinite_ncard_extremePoints_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.infinite_ncard_extremePoints_three

#check @TopComb.HyperplaneSections.IsAllFacetsStacking.ncard_add_one_mem
/--
info: 'TopComb.HyperplaneSections.IsAllFacetsStacking.ncard_add_one_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.IsAllFacetsStacking.ncard_add_one_mem

#check @TopComb.HyperplaneSections.notMem_sectionGaps_stacked_cube_four
/--
info: 'TopComb.HyperplaneSections.notMem_sectionGaps_stacked_cube_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.notMem_sectionGaps_stacked_cube_four

#check @TopComb.HyperplaneSections.oneilIso
/--
info: 'TopComb.HyperplaneSections.oneilIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.oneilIso

#check @TopComb.HyperplaneSections.coe_lower_oneilIso
/--
info: 'TopComb.HyperplaneSections.coe_lower_oneilIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.coe_lower_oneilIso

#check @TopComb.HyperplaneSections.coe_upper_oneilIso
/--
info: 'TopComb.HyperplaneSections.coe_upper_oneilIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.coe_upper_oneilIso

#check @TopComb.HyperplaneSections.isGreatest_ncard_antichain
/--
info: 'TopComb.HyperplaneSections.isGreatest_ncard_antichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.isGreatest_ncard_antichain

#check @TopComb.HyperplaneSections.antichain_odd_iff
/--
info: 'TopComb.HyperplaneSections.antichain_odd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.antichain_odd_iff

#check @TopComb.HyperplaneSections.antichain_even_iff
/--
info: 'TopComb.HyperplaneSections.antichain_even_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.antichain_even_iff

#check @TopComb.HyperplaneSections.ncard_centralAntichain
/--
info: 'TopComb.HyperplaneSections.ncard_centralAntichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.ncard_centralAntichain

#check @TopComb.HyperplaneSections.isGreatest_ncard_antichain_slicingPoset
/--
info: 'TopComb.HyperplaneSections.isGreatest_ncard_antichain_slicingPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.isGreatest_ncard_antichain_slicingPoset

#check @TopComb.HyperplaneSections.ncard_vertices_eq_two_pow_mul
/--
info: 'TopComb.HyperplaneSections.ncard_vertices_eq_two_pow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.ncard_vertices_eq_two_pow_mul

#check @TopComb.HyperplaneSections.ncard_section_eq_two_pow_mul
/--
info: 'TopComb.HyperplaneSections.ncard_section_eq_two_pow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.ncard_section_eq_two_pow_mul

#check @TopComb.HyperplaneSections.even_ncard_extremePoints_section
/--
info: 'TopComb.HyperplaneSections.even_ncard_extremePoints_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.even_ncard_extremePoints_section

#check @TopComb.HyperplaneSections.even_ncard_section_cube
/--
info: 'TopComb.HyperplaneSections.even_ncard_section_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.even_ncard_section_cube

#check @TopComb.HyperplaneSections.two_mul_mem_sectionVertexNumbers_cube
/--
info: 'TopComb.HyperplaneSections.two_mul_mem_sectionVertexNumbers_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneSections.two_mul_mem_sectionVertexNumbers_cube
