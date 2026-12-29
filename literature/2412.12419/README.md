# On the Number of Vertices in Hyperplane Cross-Sections of Convex Polytopes

Jesús A. De Loera, Gyivan Lopez-Campos, Antonio J. Torres, *On the Number of Vertices in Hyperplane
Cross-Sections of Convex Polytopes*, arXiv (2024).

Source: arXiv:2412.12419 — https://arxiv.org/abs/2412.12419

Formalized in this collection; the authors of the paper were not involved.

The paper studies how many vertices a section of a convex polytope by a hyperplane can have. For
polytopes of dimension d with n vertices the maximum is 2(n − 2) for d = 3 and ⌊n/2⌋⌈n/2⌉ for d ≥ 4,
and cyclic polytopes attain it. All numbers of vertices of sections are determined for cyclic
polytopes and for cubes of dimension at most 7. For cubes of every dimension the first missing
numbers are determined, and for even dimension greater than 4 the number just below the maximum is
missing. Infinitely many 3-dimensional polytopes with a missing number have graphs that are
3-connected but not 4-connected. The vertices and edges that a hyperplane meets form a maximal
antichain in a partial order that depends only on the direction. Theorems 1.1 to 1.5, Corollary
1.5.1, Lemma 2.1, Theorem 2.3, Propositions 3.1, 4.1, 4.3 and 5.1 to 5.3, Corollary 4.3.1, Lemma 3.3
for simplicial polytopes, Lemma 5.6 for dimension at least 6, and Lemma 5.7 with a different
description of the largest antichains.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, dimension 3 | `TopComb.HyperplaneSections.isGreatest_section_three` | proved | For n ≥ 4 the largest number of vertices of a section of a 3-dimensional polytope with n vertices by a plane is 2(n − 2). |
| Theorem 1.1, dimension at least 4 | `TopComb.HyperplaneSections.isGreatest_section_of_four_le` | proved | For 4 ≤ d < n the largest number of vertices of a section of a d-dimensional polytope with n vertices by a hyperplane is ⌊n/2⌋⌈n/2⌉. |
| Theorem 1.1, cyclic polytopes | `TopComb.HyperplaneSections.maxSectionVertices_le_cyclicPolytope` | proved | Among the polytopes of dimension d ≥ 3 with n vertices in d-dimensional space the cyclic polytopes have the largest maximal number of vertices of a section, with the values of Theorem 1.1. |
| Theorem 2.3, dimension at least 4 | `TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope` | proved | For a cyclic polytope with N + 1 vertices in dimension D ≥ 4 the numbers of vertices of sections are the numbers ab + i with a, b ≤ N, i ≤ D and a + b + i = N + 1. |
| Theorem 2.3, dimension 3 | `TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope_three` | proved | For a 3-dimensional cyclic polytope with N + 1 ≥ 4 vertices the numbers of vertices of sections are all numbers from 1 to 2(N − 1). |
| Lemma 2.1 | `TopComb.HyperplaneSections.exists_section_disjoint_extremePoints` | proved | For every section there is a parallel section that contains no vertex of the polytope and has at least as many vertices. |
| Section 1, vertices of a section | `TopComb.HyperplaneSections.ncard_extremePoints_section` | proved | The number of vertices of a section is the number of vertices of the polytope on the hyperplane plus the number of edges with ends strictly on different sides. |
| Theorem 1.1, upper bound | `TopComb.HyperplaneSections.ncard_extremePoints_section_le` | proved | A section of a polytope with n vertices by a hyperplane that does not contain the polytope has at most ⌊n/2⌋⌈n/2⌉ vertices. |
| Theorem 1.1, upper bound in dimension 3 | `TopComb.HyperplaneSections.ncard_extremePoints_section_le_of_three` | proved | For a 3-dimensional polytope with n vertices the bound is 2(n − 2). |
| Theorem 1.2 | `TopComb.HyperplaneSections.exists_partialOrder_isMaxAntichain` | proved | For every linear functional there is a partial order on the vertices and the edges on which the functional is not constant such that for every level the elements whose relative interior meets the hyperplane form a maximal antichain. |
| Theorem 1.2, the slicing poset | `TopComb.HyperplaneSections.isMaxAntichain_slice` | proved | The same for the order that is given by increasing paths in the graph of the polytope. |
| Section 4, number of elements | `TopComb.HyperplaneSections.ncard_slice` | proved | The number of elements of this antichain is the number of vertices of the section. |
| Theorem 1.2, closed edges | `TopComb.HyperplaneSections.exists_vertex_lt_edge` | proved | A vertex that is not maximal for the functional is smaller than an edge that contains it. |
| Proposition 4.1, neighbors | `TopComb.HyperplaneSections.exists_adj_gt` | proved | A vertex on the hyperplane has a neighbor strictly above the hyperplane if the polytope has a point there. |
| Proposition 4.1, connectedness | `TopComb.HyperplaneSections.connected_induce_gt` | proved | The vertices strictly above a hyperplane induce a connected subgraph if the polytope has a point there. |
| Proposition 3.1 | `TopComb.HyperplaneSections.mem_sectionGaps_of_isVertexConnected` | proved | If the graph of a polytope is k-connected and no face has exactly r vertices, where 0 < r < k, then no section has exactly r vertices, although some section has more. |
| Theorem 1.3 | `TopComb.HyperplaneSections.infinite_ncard_extremePoints_three` | proved | The 3-dimensional polytopes with a missing number whose graphs are 3-connected but not 4-connected have infinitely many different numbers of vertices. |
| Theorem 1.3, dimension d | `TopComb.HyperplaneSections.infinite_ncard_extremePoints_of_mem_sectionGaps` | proved | For d ≥ 3 the same holds for d-dimensional polytopes for which d + 1 is missing and whose graphs are d-connected but not (d + 1)-connected. |
| Theorem 1.3, many vertices | `TopComb.HyperplaneSections.exists_mem_sectionGaps_not_isVertexConnected` | proved | For d ≥ 3 and every m there is a simplicial polytope of this kind with more than m vertices. |
| Section 3.1, existence | `TopComb.HyperplaneSections.exists_isAllFacetsStacking` | proved | Pyramids can be stacked onto all facets of a polytope, one after the other. |
| Section 3.1, faces | `TopComb.HyperplaneSections.IsFacetStacking.isFace_iff` | proved | The proper faces of a polytope with stacked facets are the proper faces of the old polytope that are not stacked facets and the pyramids over the proper faces of the stacked facets. |
| Section 3.1, faces of pyramids | `TopComb.HyperplaneSections.isFace_pyramid_iff` | proved | The faces of a pyramid are the faces of the base and the pyramids over them. |
| Section 3.1, vertices | `TopComb.HyperplaneSections.IsFacetStacking.extremePoints_eq` | proved | The vertices are the old vertices and the apices. |
| Section 3.1, edges | `TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_iff` | proved | In dimension at least 3 the edges between old vertices are the old edges. |
| Section 3.1, edges at an apex | `TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_apex_iff` | proved | In dimension at least 3 an apex is joined exactly with the vertices of its facet. |
| Section 3.1, simplicial polytopes | `TopComb.HyperplaneSections.IsFacetStacking.isSimplicial` | proved | Stacking keeps a simplicial polytope simplicial. |
| Section 3.1, crossed facets | `TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_add_le` | proved | Every stacked facet with vertices strictly on both sides of a hyperplane gives a further vertex of the section. |
| Section 3.1, no crossed facet | `TopComb.HyperplaneSections.IsFacetStacking.crossings_eq` | proved | If the hyperplane separates old vertices and crosses no stacked facet, then the section keeps its vertices. |
| Section 3.1, other hyperplanes | `TopComb.HyperplaneSections.IsFacetStacking.exists_of_not_separated` | proved | If the hyperplane does not separate old vertices, then the section is a proper face or has at most as many vertices as a stacked facet. |
| Section 3.1, two facets | `TopComb.HyperplaneSections.two_le_ncard_crossedFacets` | proved | In dimension at least 3 a hyperplane that crosses an edge crosses at least two facets. |
| Lemma 3.3, all sections | `TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_trichotomy` | proved | A section of a simplicial d-polytope with all facets stacked has at most d vertices, or at least d + 2 vertices, or it is a section of the old polytope that crosses no facet. |
| Theorem 1.3, connectivity | `TopComb.HyperplaneSections.IsAllFacetsStacking.not_isVertexConnected` | proved | The graph of a simplicial d-polytope with all facets stacked is not (d + 1)-connected, for d ≥ 3. |
| Lemma 3.3, simplicial polytopes | `TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps` | proved | Let d ≥ 3. If d + 1 is missing for a simplicial d-polytope, then it is also missing after pyramids are stacked onto all facets. |
| Proposition 3.2, tetrahedron | `TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps_of_isSimplex` | proved | For a d-simplex with all facets stacked, d ≥ 3, the number d + 1 is missing. |
| Lemma 3.3, pyramids over faces | `TopComb.HyperplaneSections.IsAllFacetsStacking.ncard_add_one_mem` | proved | If a proper face of a facet has r vertices, then the polytope with all facets stacked has a section with r + 1 vertices. |
| Lemma 3.3, the 4-dimensional cube | `TopComb.HyperplaneSections.notMem_sectionGaps_stacked_cube_four` | proved | The number 5 is missing for the 4-dimensional cube, and it is not missing after pyramids are stacked onto all facets. |
| Corollary 4.3.1 | `TopComb.HyperplaneSections.oneilIso` | proved | For a functional without zero coefficients the slicing poset of the cube is isomorphic to the extended poset of O’Neil. |
| Proposition 4.3, lower ends | `TopComb.HyperplaneSections.coe_lower_oneilIso` | proved | For positive coefficients the isomorphism keeps the lower ends of the edges. |
| Proposition 4.3, upper ends | `TopComb.HyperplaneSections.coe_upper_oneilIso` | proved | For positive coefficients the isomorphism keeps the upper ends of the edges. |
| Proposition 5.1, sections | `TopComb.HyperplaneSections.ncard_section_eq_two_pow_mul` | proved | If i coefficients are zero, then the section has 2 to the power i times as many vertices as the section of the face where these coordinates vanish. |
| Proposition 5.1, sides | `TopComb.HyperplaneSections.ncard_vertices_eq_two_pow_mul` | proved | The same factor holds for the vertices of the cube on the hyperplane and on each side of it. |
| Proposition 5.2 | `TopComb.HyperplaneSections.even_ncard_section_cube` | proved | If d is even and the hyperplane contains no vertex of the cube, then the section has an even number of vertices. |
| Proposition 5.2, polytopes | `TopComb.HyperplaneSections.even_ncard_extremePoints_section` | proved | The same holds for every polytope whose vertices have even degrees. |
| Proposition 5.3 | `TopComb.HyperplaneSections.two_mul_mem_sectionVertexNumbers_cube` | proved | If a section of the d-cube has k vertices, then a section of the (d + 1)-cube has 2k vertices. |
| Lemma 5.7, width | `TopComb.HyperplaneSections.isGreatest_ncard_antichain` | proved | For d ≥ 1 the largest antichains in the extended poset of O’Neil have ⌈d/2⌉ times the binomial coefficient of d over ⌊d/2⌋ elements. |
| Lemma 5.7, slicing poset | `TopComb.HyperplaneSections.isGreatest_ncard_antichain_slicingPoset` | proved | The same width for the slicing poset of the cube and every functional without zero coefficients. |
| Lemma 5.7, odd dimension | `TopComb.HyperplaneSections.antichain_odd_iff` | proved | For odd d ≥ 3 the only largest antichain consists of the edges between the two middle levels. |
| Lemma 5.7, even dimension | `TopComb.HyperplaneSections.antichain_even_iff` | proved | For even d ≥ 4 the largest antichains arise by choosing for each vertex of the middle level either all edges upwards or all edges downwards. |
| Lemma 5.7, number of elements | `TopComb.HyperplaneSections.ncard_centralAntichain` | proved | For even d ≥ 2 each of these choices gives an antichain with the maximal number of elements. |
| Section 5, functionals on the cube | `TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff` | proved | The numbers of vertices of sections of the cube are the positive cut numbers for nonnegative coefficients in increasing order and levels that are not above the center. |
| Section 5, maximum | `TopComb.HyperplaneSections.isGreatest_sectionVertexNumbers_cube` | proved | The largest number of vertices of a section of the cube of dimension d ≥ 1 is ⌈d/2⌉ times the binomial coefficient of d over ⌊d/2⌋. This is a theorem of O’Neil. |
| Theorem 1.4 | `TopComb.HyperplaneSections.sectionGaps_cube_inter_Iic` | proved | For d ≥ 4 the missing numbers up to 4d − 10 are those that are neither a power of two below the number of vertices of the cube nor one of d, 2d − 2, 3d − 5, 3d − 4. |
| Theorem 1.4, small numbers | `TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff_of_le` | proved | A number up to 4d − 10 is the number of vertices of a section if and only if it is one of these numbers. |
| Theorem 1.5 | `TopComb.HyperplaneSections.mem_sectionGaps_cube_of_even` | proved | For even d > 4 the maximum for the cube of dimension d minus one is not the number of vertices of a section. |
| Lemma 5.6, dimension at least 6 | `TopComb.HyperplaneSections.le_cubeCut_of_four_le` | proved | If at least four vertices of the cube of dimension d ≥ 6 lie strictly on each side of the hyperplane, then the section has at least 4d − 9 vertices. |
| Lemma 5.6, dimension 4 | `TopComb.HyperplaneSections.exists_cubeCut_dimension_four` | proved | In dimension 4 the hyperplane where the sum of the coordinates is 2 has five vertices of the cube on each side, and its section has 6 vertices. |
| Lemma 5.6, dimension 5 | `TopComb.HyperplaneSections.exists_cubeCut_dimension_five` | proved | In dimension 5 the hyperplane where the sum of the coordinates is 2 has 6 and 16 vertices of the cube on its sides, and its section has 10 vertices. |
| Corollary 1.5.1, dimension 2 | `TopComb.HyperplaneSections.sectionVertexNumbers_cube_two` | proved | For the square the numbers are 1 and 2. |
| Corollary 1.5.1, dimension 3 | `TopComb.HyperplaneSections.sectionVertexNumbers_cube_three` | proved | For the cube of dimension 3 the numbers are 1 to 6. |
| Corollary 1.5.1, dimension 4 | `TopComb.HyperplaneSections.sectionVertexNumbers_cube_four` | proved | For dimension 4 the numbers are 1 to 12 except for 3 and 5. |
| Corollary 1.5.1, dimension 5 | `TopComb.HyperplaneSections.sectionVertexNumbers_cube_five` | proved | For dimension 5 the numbers are 1 to 30 except for 3, 6, 7 and 9. |
| Corollary 1.5.1, dimension 6 | `TopComb.HyperplaneSections.sectionVertexNumbers_cube_six` | proved | For dimension 6 the numbers are 1 to 60 except for 3, 5, 7, 9, 11, 12 and 59. |
| Corollary 1.5.1, dimension 7 | `TopComb.HyperplaneSections.sectionVertexNumbers_cube_seven` | proved | For dimension 7 the numbers are 1 to 140 except for 3, 5, 6, 9, 10, 11, 13, 14, 15 and 18. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HyperplaneSections.isGreatest_section_three` | [Lean file](../../lib/TopComb/HyperplaneSections/Cyclic.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.isGreatest_section_of_four_le` | [Lean file](../../lib/TopComb/HyperplaneSections/Cyclic.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.maxSectionVertices_le_cyclicPolytope` | [Lean file](../../lib/TopComb/HyperplaneSections/Cyclic.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope` | [Lean file](../../lib/TopComb/HyperplaneSections/Cyclic.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope_three` | [Lean file](../../lib/TopComb/HyperplaneSections/Cyclic.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.exists_section_disjoint_extremePoints` | [Lean file](../../lib/TopComb/HyperplaneSections/UpperBound.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.ncard_extremePoints_section` | [Lean file](../../lib/TopComb/HyperplaneSections/Basic.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.ncard_extremePoints_section_le` | [Lean file](../../lib/TopComb/HyperplaneSections/UpperBound.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.ncard_extremePoints_section_le_of_three` | [Lean file](../../lib/TopComb/HyperplaneSections/UpperBound.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.exists_partialOrder_isMaxAntichain` | [Lean file](../../lib/TopComb/HyperplaneSections/SlicingPoset.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.isMaxAntichain_slice` | [Lean file](../../lib/TopComb/HyperplaneSections/SlicingPoset.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.ncard_slice` | [Lean file](../../lib/TopComb/HyperplaneSections/SlicingPoset.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.exists_vertex_lt_edge` | [Lean file](../../lib/TopComb/HyperplaneSections/SlicingPoset.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.exists_adj_gt` | [Lean file](../../lib/TopComb/HyperplaneSections/UpperBound.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.connected_induce_gt` | [Lean file](../../lib/TopComb/HyperplaneSections/UpperBound.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.mem_sectionGaps_of_isVertexConnected` | [Lean file](../../lib/TopComb/HyperplaneSections/ConnectivityGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.infinite_ncard_extremePoints_three` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.infinite_ncard_extremePoints_of_mem_sectionGaps` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.exists_mem_sectionGaps_not_isVertexConnected` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.exists_isAllFacetsStacking` | [Lean file](../../lib/TopComb/HyperplaneSections/FacetStacking.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.isFace_iff` | [Lean file](../../lib/TopComb/HyperplaneSections/FacetStacking.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.isFace_pyramid_iff` | [Lean file](../../lib/TopComb/HyperplaneSections/FacetStacking.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.extremePoints_eq` | [Lean file](../../lib/TopComb/HyperplaneSections/FacetStacking.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_iff` | [Lean file](../../lib/TopComb/HyperplaneSections/FacetStacking.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.isFace_segment_apex_iff` | [Lean file](../../lib/TopComb/HyperplaneSections/FacetStacking.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.isSimplicial` | [Lean file](../../lib/TopComb/HyperplaneSections/FacetStacking.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_add_le` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.crossings_eq` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.exists_of_not_separated` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.two_le_ncard_crossedFacets` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_trichotomy` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsAllFacetsStacking.not_isVertexConnected` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsAllFacetsStacking.mem_sectionGaps_of_isSimplex` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.IsAllFacetsStacking.ncard_add_one_mem` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedCube.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.notMem_sectionGaps_stacked_cube_four` | [Lean file](../../lib/TopComb/HyperplaneSections/StackedCube.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.oneilIso` | [Lean file](../../lib/TopComb/HyperplaneSections/ONeilPoset.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.coe_lower_oneilIso` | [Lean file](../../lib/TopComb/HyperplaneSections/ONeilPoset.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.coe_upper_oneilIso` | [Lean file](../../lib/TopComb/HyperplaneSections/ONeilPoset.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.ncard_section_eq_two_pow_mul` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.ncard_vertices_eq_two_pow_mul` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.even_ncard_section_cube` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.even_ncard_extremePoints_section` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.two_mul_mem_sectionVertexNumbers_cube` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeSections.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.isGreatest_ncard_antichain` | [Lean file](../../lib/TopComb/HyperplaneSections/PosetWidth.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.isGreatest_ncard_antichain_slicingPoset` | [Lean file](../../lib/TopComb/HyperplaneSections/PosetWidth.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.antichain_odd_iff` | [Lean file](../../lib/TopComb/HyperplaneSections/PosetWidth.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.antichain_even_iff` | [Lean file](../../lib/TopComb/HyperplaneSections/PosetWidth.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.ncard_centralAntichain` | [Lean file](../../lib/TopComb/HyperplaneSections/PosetWidth.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeGraph.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.isGreatest_sectionVertexNumbers_cube` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionGaps_cube_inter_Iic` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff_of_le` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.mem_sectionGaps_cube_of_even` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeGaps.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.le_cubeCut_of_four_le` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeSmallCuts.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.exists_cubeCut_dimension_four` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeTable.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.exists_cubeCut_dimension_five` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeTable.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionVertexNumbers_cube_two` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeTable.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionVertexNumbers_cube_three` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeTable.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionVertexNumbers_cube_four` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeTable.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionVertexNumbers_cube_five` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeTable.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionVertexNumbers_cube_six` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeTable.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |
| `TopComb.HyperplaneSections.sectionVertexNumbers_cube_seven` | [Lean file](../../lib/TopComb/HyperplaneSections/CubeTable.lean) | [Audit](../../lib/Audit/HyperplaneSections.lean) |

## Differences from the paper

In Theorem 1.2 an edge belongs to the antichain if its relative interior meets the hyperplane. A
vertex on the hyperplane is comparable with the edges that contain it.

Lemma 5.6 is formalized for d ≥ 6. For d = 4 and d = 5 the hyperplane where the sum of the
coordinates is 2 gives sections with 6 and 10 vertices, and 4d − 9 is 7 and 11. In Theorem 1.4 the
numbers 6 and 10 are 2d − 2 and 3d − 5, and the formal proof covers all d ≥ 4.

Lemma 3.3 is formalized for simplicial polytopes, which is the case that Theorem 1.3 needs. For the
4-dimensional cube the number 5 is missing, and after stacking the pyramid over a square is a
section with 5 vertices.

In Lemma 5.7 the width is formalized for d ≥ 1 and the description of the largest antichains for d ≥
3. For odd d there is one, the edges between the two middle levels. For even d each vertex of the
middle level contributes either all its edges upwards or all its edges downwards, so that there are
several.

The maximum for the cube is proved by counting edges between the levels of the cube. The paper cites
O’Neil. The same count is used for Theorem 1.5.

For Corollary 1.5.1 the paper uses a computation. In the formal proof the attained numbers are
checked by the kernel from a list of integral coefficients and levels, and the missing numbers
follow from Theorems 1.4 and 1.5 and the maximum.

The bound of Theorem 1.1 is stated for polytopes in every finite-dimensional space. In lower
dimension than the space the hyperplane must not contain the polytope.


## Not formalized

- Proposition 3.2 for the cube, the octahedron and the icosahedron with all facets stacked.
- The algorithm of Section 4 and the computational data.

## Sources consulted

- arXiv:2412.12419v3 (full text)
