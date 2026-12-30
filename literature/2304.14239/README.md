# The Best Ways to Slice a Polytope

Marie-Charlotte Brandenburg, Jesús A. De Loera, Chiara Meroni, *The Best Ways to Slice a Polytope*,
arXiv (2023).

Source: arXiv:2304.14239 — https://arxiv.org/abs/2304.14239

Formalized in this collection; the authors of the paper were not involved.

The paper studies all sections of a convex polytope by hyperplanes. The space of hyperplanes is
divided into finitely many slicing chambers, in two different ways. On each chamber the
combinatorial type of the section is fixed, and the integral of a polynomial over the section is a
rational function of the parameters of the hyperplane. This gives bounds for the number of
combinatorial types of sections. There are analogous results for projections, and algorithms for
optimal sections and projections. Theorems 1.1 and 1.2, Theorem 1.3 (ii) and (iii), the results of
Sections 2 and 3 except Theorem 2.14, and Lemma 4.7. Theorem 1.1 (i) is stated with the signs of the
vertices.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (i), same signs | `TopComb.PolytopeSections.SameVertexSigns.sectionOrderIso` | proved | If two hyperplanes give the vertices of a polytope P the same signs, up to a common change of sign, then the face lattices of the two sections are isomorphic. |
| Theorem 1.1 (i), the isomorphism | `TopComb.PolytopeSections.SameVertexSigns.coe_sectionOrderIso` | proved | The isomorphism maps the section of a face G of P by the first hyperplane to the section of G by the second hyperplane, for each face G whose relative interior meets the first hyperplane. |
| Theorem 1.1 (i), same edges | `TopComb.PolytopeSections.sameVertexSigns_iff_forall_adj` | proved | Two hyperplanes that contain no vertex of P give the vertices the same signs, up to a common change of sign, if and only if they intersect the same edges of P. |
| Theorem 1.1 (i), same faces | `TopComb.PolytopeSections.sameVertexSigns_iff_forall_isFace` | proved | Two arbitrary hyperplanes give the vertices the same signs, up to a common change of sign, if and only if they meet the relative interiors of the same faces of P. |
| Theorem 1.1 (i), one triangulation | `TopComb.PolytopeSections.exists_isSectionTriangulation` | proved | One finite list of tuples of pairs of vertices of P describes a triangulation of the section, without additional vertices, for all hyperplanes that give the vertices the same signs up to a common change of sign. |
| Theorem 1.1 (i), first decomposition | `TopComb.PolytopeSections.equivalentSections_rotationalChamber` | proved | Hyperplanes in the same slicing chamber of the first decomposition give the vertices the same signs and intersect the same edges. Their sections are combinatorially equivalent and have a common triangulation. |
| Theorem 1.1 (i), second decomposition | `TopComb.PolytopeSections.equivalentSections_translationalChamber` | proved | The same statement for the slicing chambers of the second decomposition. |
| Theorem 1.1 (i), triangle, edges | `TopComb.PolytopeSections.triangle_edge_inter_nonempty_iff` | proved | The lines x + y = 0 and x + y = 1/2 intersect the same edges of the triangle with the vertices (0,0), (1,0) and (0,1). |
| Theorem 1.1 (i), triangle, sections | `TopComb.PolytopeSections.isEmpty_faceLattice_triangle_orderIso` | proved | The sections of the triangle by these two lines are not combinatorially equivalent. |
| Theorem 1.1 (i), square, edges | `TopComb.PolytopeSections.square_edge_inter_nonempty_iff` | proved | The lines x + y/2 = 1/4 and x/2 + y = 1/4 intersect the same edges of the unit square. |
| Theorem 1.1 (i), square, signs | `TopComb.PolytopeSections.sameVertexSigns_square` | proved | These two lines contain no vertex of the square and give the vertices the same signs. |
| Theorem 1.1 (i), square, sweep arrangement | `TopComb.PolytopeSections.exists_vertices_square_lt_and_gt` | proved | The normal vectors of the two lines, with either sign, lie in different regions of the sweep arrangement of the square. |
| Theorem 1.2 | `TopComb.PolytopeSections.card_sectionType_le_pow_mul` | proved | A polytope with n vertices in a space of dimension d has at most n^(2d+1) · 2^d combinatorial types of hyperplane sections. |
| Theorem 1.2, a bound of lower order | `TopComb.PolytopeSections.card_sectionType_le_pow` | proved | The number of combinatorial types of hyperplane sections is at most 2(2n − 1)^d. |
| Theorem 1.2, families of hyperplanes | `TopComb.PolytopeSections.card_le_of_pairwise_isEmpty_orderIso` | proved | A family of hyperplanes whose sections are pairwise not combinatorially equivalent is finite and satisfies both bounds. |
| Theorem 1.2, representatives | `TopComb.PolytopeSections.exists_section_representatives` | proved | A finite set of hyperplanes that satisfies both bounds represents all combinatorial types of sections. |
| Theorem 1.3 (ii), sections | `TopComb.PolytopeSections.exists_polyTime_max_faceCount_section` | proved | For fixed d ≥ 1 and k, a hyperplane whose section of a rational polytope has the largest number of k-faces, and this number, can be computed in polynomial time. |
| Theorem 1.3 (ii), halfspaces | `TopComb.PolytopeSections.exists_polyTime_max_faceCount_halfspace` | proved | For fixed d ≥ 1 and k, a closed halfspace with the origin on its boundary whose intersection with a rational polytope has the largest number of k-faces, and this number, can be computed in polynomial time. |
| Theorem 1.3 (iii), maximum | `TopComb.PolytopeSections.exists_polyTime_max_faceWeight` | proved | For fixed d ≥ 1 and k, a hyperplane for which the sum of the weights of the (k + 1)-faces of a rational polytope that it meets is largest, and this sum, can be computed in polynomial time. |
| Theorem 1.3 (iii), minimum | `TopComb.PolytopeSections.exists_polyTime_min_faceWeight` | proved | The same for the smallest sum. |
| Theorem 1.3 (iii), weights | `TopComb.PolytopeSections.exists_faceWeight_eq` | proved | Every function from the faces of the polytope to the rational numbers is given by a list with one weight for each face. |
| Section 4.1, k-faces of a section | `TopComb.PolytopeSections.faceCount_section` | proved | The number of k-faces of the section of P by H is the number of k-faces of P in H plus the number of (k + 1)-faces of P with points strictly on both sides of H. |
| Section 4.1, k-faces of a halfspace section | `TopComb.PolytopeSections.faceCount_halfspace` | proved | The number of k-faces of the part of P in a closed halfspace is the number of k-faces of P that lie in the hyperplane or have a point in the open halfspace, plus the number of (k + 1)-faces with points strictly on both sides. |
| Lemma 2.1 | `TopComb.PolytopeSections.equivalentSections_connectedComponentIn_central` | proved | Hyperplanes through the origin with normal vectors in one open chamber of the central arrangement intersect the same edges of P, and their sections are combinatorially equivalent. |
| Lemma 2.3 | `TopComb.PolytopeSections.setIntegral_convexHull_linear_pow` | proved | The formula for the integral of a power of a linear form over a simplex. |
| Lemma 2.4 | `TopComb.PolytopeSections.prod_pow_eq_sum_pow_linear` | proved | A monomial is an explicit linear combination of powers of linear forms. |
| Theorem 2.5 | `TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_central` | proved | For unit normal vectors u in one open chamber of the central arrangement the integral of a polynomial over the section is a quotient of two polynomials in u with bounded degrees, and the denominator is positive on the chamber. |
| Remark 2.6, continuity | `TopComb.PolytopeSections.continuousWithinAt_sectionIntegral` | proved | The integral over the section is continuous at hyperplanes that contain no facet of P. |
| Remark 2.6, closure of a chamber | `TopComb.PolytopeSections.exists_sectionIntegral_eq_div_of_mem_closure` | proved | The rational function also gives the integral at the limits of a chamber where the hyperplane contains no facet and the denominator is not zero. |
| Lemma 2.8, combinatorial type | `TopComb.PolytopeSections.equivalentSections_connectedComponentIn_parallel` | proved | Parallel hyperplanes in one open chamber of the parallel arrangement intersect the same edges of P, and their sections are combinatorially equivalent. |
| Lemma 2.8, normal fans | `TopComb.PolytopeSections.normalFan_section_eq_of_mem_connectedComponentIn` | proved | The sections by the parallel hyperplanes of one open chamber have the same normal fan. |
| Theorem 2.12 | `TopComb.PolytopeSections.sectionIntegral_eq_eval_of_mem_parallel` | proved | For a fixed unit normal vector and one open chamber of the parallel arrangement the integral of a polynomial of degree D over the section is a polynomial in the position β of the hyperplane, of degree at most D + d − 1. |
| Lemma 2.17 | `TopComb.PolytopeSections.exists_vertices_projection` | proved | Let P contain the origin in its interior. For directions in one open chamber of the central arrangement of the polar polytope the projections of P are combinatorially equivalent, and their vertices are the images of a fixed set of vertices of P. |
| Theorem 2.18 | `TopComb.PolytopeSections.exists_polynomial_integral_projection_of_isPreconnected` | proved | For unit vectors u in one such chamber the integral of a polynomial of degree D over the projection of P is a polynomial in u of degree at most 2D + 1. |
| Remark 2.19, degree | `TopComb.PolytopeSections.two_mul_add_one_le_degree_bound` | proved | The number 2D + 1 is at most the degree bound 2d(D + 1) − 1 of the paper. |
| Remark 2.19, volume | `TopComb.PolytopeSections.exists_vector_volume_projection` | proved | For directions with the same upper facets the volume of the projection is a linear function of the unit vector u. |
| Lemma 3.1, oriented matroid | `TopComb.PolytopeSections.range_vertexSigns_eq` | proved | For t in one cell of the cocircuit arrangement the hyperplanes through the origin give the same set of sign vectors on the vertices of P + t. |
| Lemma 3.1 (ii) | `TopComb.PolytopeSections.nonempty_vadd_inter_iff` | proved | Hyperplanes through the origin that give the vertices of P + t and of P + t′ the same signs intersect the same edges of P. |
| Proposition 3.3, hyperplanes | `TopComb.PolytopeSections.ncard_cocircuit_hyperplanes_le` | proved | The cocircuit arrangement of a polytope with n vertices has at most C(n, d) hyperplanes. |
| Proposition 3.3, regions | `TopComb.PolytopeSections.card_regions_cocircuitArrangement_le_pow` | proved | The cocircuit arrangement has at most 2n^(d²) regions, for n ≥ 1. |
| Proposition 3.3 and Theorem 1.1 (ii) | `TopComb.PolytopeSections.ncard_rotationalChambers_le_pow` | proved | The first decomposition has at most 4n^(d² + d) · 2^(2d) slicing chambers, including the chambers of lower dimension. |
| Theorem 3.4 and Proposition 3.5 | `TopComb.PolytopeSections.sectionIntegral_vadd_eq_div_of_mem_rotationalChamber` | proved | On one slicing chamber of the first decomposition the integral of a polynomial over the section of P + t by the hyperplane through the origin with the unit normal vector u is a quotient of a polynomial in (t, u) and a polynomial in u, with the degree bounds of the paper. |
| Theorem 3.4, fixed signs | `TopComb.PolytopeSections.exists_sectionIntegral_vadd_eq_div` | proved | The same for all pairs (t, u) that give the vertices the same signs. The numerator has a smaller degree bound. |
| Lemma 3.7 | `TopComb.PolytopeSections.exists_equiv_strictMono` | proved | For directions u in one region of the sweep arrangement the linear form with the coefficients u orders the vertices of P in the same way. |
| Proposition 3.9, hyperplanes | `TopComb.PolytopeSections.ncard_sweep_hyperplanes_le` | proved | The sweep arrangement of a polytope with n vertices has at most C(n, 2) hyperplanes. |
| Proposition 3.9, regions | `TopComb.PolytopeSections.card_regions_sweepArrangement_le_pow` | proved | The sweep arrangement has at most 2n^(2d) regions, for n ≥ 1. |
| Proposition 3.9 and Theorem 1.1 (ii) | `TopComb.PolytopeSections.ncard_translationalChambers_le_pow` | proved | The second decomposition has at most 6n^(2d + 1) · 2^d slicing chambers, including the chambers of lower dimension. |
| Theorem 3.10 and Proposition 3.11 | `TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_translationalChamber` | proved | On one slicing chamber of the second decomposition the integral of a polynomial over the section of P is a quotient of a polynomial in (u, β) and a polynomial in u, with the degree bounds of the paper, for unit normal vectors u. |
| Propositions 3.5 and 3.11, number of edges | `TopComb.PolytopeSections.ncard_crossing_add_le` | proved | A hyperplane with vertices of P on both sides crosses at most f₁(P) − (d − 1) edges of P, where f₁(P) is the number of edges. |
| Lemma 4.7 | `TopComb.PolytopeSections.exists_pyramid_section_lt` | proved | For d ≥ 2 and a convex body K of dimension d − 1 in a hyperplane there is a pyramid with the base K such that every other hyperplane section has smaller volume than K. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PolytopeSections.SameVertexSigns.sectionOrderIso` | [Lean file](../../lib/TopComb/PolytopeSections/SectionTypes.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.SameVertexSigns.coe_sectionOrderIso` | [Lean file](../../lib/TopComb/PolytopeSections/SectionTypes.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.sameVertexSigns_iff_forall_adj` | [Lean file](../../lib/TopComb/PolytopeSections/SectionTypes.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.sameVertexSigns_iff_forall_isFace` | [Lean file](../../lib/TopComb/PolytopeSections/SectionTypes.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_isSectionTriangulation` | [Lean file](../../lib/TopComb/PolytopeSections/SectionTriangulation.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.equivalentSections_rotationalChamber` | [Lean file](../../lib/TopComb/PolytopeSections/SlicingChambers.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.equivalentSections_translationalChamber` | [Lean file](../../lib/TopComb/PolytopeSections/SlicingChambers.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.triangle_edge_inter_nonempty_iff` | [Lean file](../../lib/TopComb/PolytopeSections/EdgeExamples.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.isEmpty_faceLattice_triangle_orderIso` | [Lean file](../../lib/TopComb/PolytopeSections/EdgeExamples.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.square_edge_inter_nonempty_iff` | [Lean file](../../lib/TopComb/PolytopeSections/EdgeExamples.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.sameVertexSigns_square` | [Lean file](../../lib/TopComb/PolytopeSections/EdgeExamples.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_vertices_square_lt_and_gt` | [Lean file](../../lib/TopComb/PolytopeSections/EdgeExamples.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.card_sectionType_le_pow_mul` | [Lean file](../../lib/TopComb/PolytopeSections/NumberOfTypes.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.card_sectionType_le_pow` | [Lean file](../../lib/TopComb/PolytopeSections/NumberOfTypes.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.card_le_of_pairwise_isEmpty_orderIso` | [Lean file](../../lib/TopComb/PolytopeSections/NumberOfTypes.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_section_representatives` | [Lean file](../../lib/TopComb/PolytopeSections/NumberOfTypes.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_polyTime_max_faceCount_section` | [Lean file](../../lib/TopComb/PolytopeSections/OptimalFaceCounts.lean) | [Audit](../../lib/Audit/PolytopeSectionsAlgorithms.lean) |
| `TopComb.PolytopeSections.exists_polyTime_max_faceCount_halfspace` | [Lean file](../../lib/TopComb/PolytopeSections/OptimalFaceCounts.lean) | [Audit](../../lib/Audit/PolytopeSectionsAlgorithms.lean) |
| `TopComb.PolytopeSections.exists_polyTime_max_faceWeight` | [Lean file](../../lib/TopComb/PolytopeSections/WeightedFaceSums.lean) | [Audit](../../lib/Audit/PolytopeSectionsAlgorithms.lean) |
| `TopComb.PolytopeSections.exists_polyTime_min_faceWeight` | [Lean file](../../lib/TopComb/PolytopeSections/WeightedFaceSums.lean) | [Audit](../../lib/Audit/PolytopeSectionsAlgorithms.lean) |
| `TopComb.PolytopeSections.exists_faceWeight_eq` | [Lean file](../../lib/TopComb/PolytopeSections/WeightedFaceSums.lean) | [Audit](../../lib/Audit/PolytopeSectionsAlgorithms.lean) |
| `TopComb.PolytopeSections.faceCount_section` | [Lean file](../../lib/TopComb/PolytopeSections/SectionFaceCounts.lean) | [Audit](../../lib/Audit/PolytopeSectionsAlgorithms.lean) |
| `TopComb.PolytopeSections.faceCount_halfspace` | [Lean file](../../lib/TopComb/PolytopeSections/SectionFaceCounts.lean) | [Audit](../../lib/Audit/PolytopeSectionsAlgorithms.lean) |
| `TopComb.PolytopeSections.equivalentSections_connectedComponentIn_central` | [Lean file](../../lib/TopComb/PolytopeSections/SlicingChambers.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.setIntegral_convexHull_linear_pow` | [Lean file](../../lib/TopComb/PolytopeSections/SimplexIntegrals.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.prod_pow_eq_sum_pow_linear` | [Lean file](../../lib/TopComb/PolytopeSections/MonomialPowers.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_central` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberIntegrals.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.continuousWithinAt_sectionIntegral` | [Lean file](../../lib/TopComb/PolytopeSections/SectionLimits.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_sectionIntegral_eq_div_of_mem_closure` | [Lean file](../../lib/TopComb/PolytopeSections/SectionLimits.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.equivalentSections_connectedComponentIn_parallel` | [Lean file](../../lib/TopComb/PolytopeSections/SlicingChambers.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.normalFan_section_eq_of_mem_connectedComponentIn` | [Lean file](../../lib/TopComb/PolytopeSections/SectionNormalFans.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.sectionIntegral_eq_eval_of_mem_parallel` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberIntegrals.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_vertices_projection` | [Lean file](../../lib/TopComb/PolytopeSections/Projections.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_polynomial_integral_projection_of_isPreconnected` | [Lean file](../../lib/TopComb/PolytopeSections/ProjectionIntegrals.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.two_mul_add_one_le_degree_bound` | [Lean file](../../lib/TopComb/PolytopeSections/ProjectionIntegrals.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_vector_volume_projection` | [Lean file](../../lib/TopComb/PolytopeSections/ProjectionIntegrals.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.range_vertexSigns_eq` | [Lean file](../../lib/TopComb/PolytopeSections/SlicingChambers.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.nonempty_vadd_inter_iff` | [Lean file](../../lib/TopComb/PolytopeSections/SlicingChambers.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.ncard_cocircuit_hyperplanes_le` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberCount.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.card_regions_cocircuitArrangement_le_pow` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberCount.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.ncard_rotationalChambers_le_pow` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberCount.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.sectionIntegral_vadd_eq_div_of_mem_rotationalChamber` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberIntegrals.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_sectionIntegral_vadd_eq_div` | [Lean file](../../lib/TopComb/PolytopeSections/SectionDegrees.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_equiv_strictMono` | [Lean file](../../lib/TopComb/PolytopeSections/SlicingChambers.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.ncard_sweep_hyperplanes_le` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberCount.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.card_regions_sweepArrangement_le_pow` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberCount.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.ncard_translationalChambers_le_pow` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberCount.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.sectionIntegral_eq_div_of_mem_translationalChamber` | [Lean file](../../lib/TopComb/PolytopeSections/ChamberIntegrals.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.ncard_crossing_add_le` | [Lean file](../../lib/TopComb/PolytopeSections/SectionDimension.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |
| `TopComb.PolytopeSections.exists_pyramid_section_lt` | [Lean file](../../lib/TopComb/PolytopeSections/PyramidSections.lean) | [Audit](../../lib/Audit/PolytopeSections.lean) |

## Differences from the paper

Theorem 1.1 (i) is printed as an equivalence between belonging to the same slicing chamber and
intersecting the same edges. The formal statements use the signs of the vertices with respect to the
hyperplane, up to a common change of sign. Hyperplanes in the same chamber give the same signs, and
for hyperplanes that contain no vertex the same signs are equivalent to the same edges. For
arbitrary hyperplanes the same signs are equivalent to meeting the relative interiors of the same
faces.

Two examples show how the conditions in Theorem 1.1 (i) differ. A line through a vertex of a
triangle and a line that cuts off this vertex can intersect the same edges, although one section is
a point and the other a segment. For the square there are two lines without vertices that intersect
the same edges and belong to different chambers of the second decomposition.

The statement on triangulations in Theorem 1.1 (i) gives one common triangulation for all sections
of a chamber, which is what the proofs of the paper use. It is not a statement on every
triangulation of one of the sections.

Theorem 1.2 and Propositions 3.3 and 3.9 have explicit constants. Theorem 1.2 is proved by counting
sign vectors with a hyperplane arrangement in the dual space. The paper counts slicing chambers. The
empty section is counted as a combinatorial type, and the polytope need not be full-dimensional.

The sums in the bounds for the numbers of regions start at i = 0. In the proofs of Propositions 3.3
and 3.9 they are printed with the first term i = 1. The orders of magnitude in the propositions are
the same.

Slicing chambers of all dimensions are defined by pairs of parameters (t, u) and (u, β). A
hyperplane belongs to several pairs.

The rational functions are given by a numerator and a denominator with the degree bounds of the
paper, for unit normal vectors. The denominator depends only on u and is positive on the whole
chamber. The numerator and the denominator need not be in lowest terms.

For fixed signs of the vertices, the bound for the degree of the numerator in Proposition 3.5 has
the summand D + d in place of d(D + 1). Theorems 2.5 and 2.12 also have degree bounds.

Remark 2.6 is formalized for hyperplanes that contain no facet of P and for normal vectors at which
the denominator is not zero. The denominator can vanish at the boundary of a chamber, and at a facet
the limit of the integrals can differ from the integral over the facet.

Lemma 2.17 and Theorem 2.18 are proved with the normal vectors of the facets of P, and the
statements on the polar polytope are derived from this. The degree bound in Theorem 2.18 is 2D + 1.

In Theorem 1.3 (ii) and (iii) the input is a list of rational points in binary whose convex hull is
P. The points need not be vertices. The optimum is over all real hyperplanes, and the computed
hyperplane has integer coordinates.

The weights in Theorem 1.3 (iii) are rational and part of the input: a list of pairs of a set of
indices of points and a number. Real weights are not included.

The algorithms evaluate one integer hyperplane for each sign pattern on the points. The paper uses
the regions of the sweep arrangement and the cocircuit arrangement.

Lemma 4.7 is stated for d ≥ 2. For d = 1 all nonempty sections are points, so that the maximum is
attained more than once.


## Not formalized

- Theorem 1.3 (i), (iv) and (v) on algorithms for optimal volumes and integrals, with Propositions
  4.1 and 4.4, Lemma 4.3, Remark 4.5 and Theorem 4.6. This includes the rational functions for the
  integrals over central halfspace sections.
- Theorem 2.14 on the number of lattice points of parallel sections, with Remark 2.15.
- Propositions 4.8 and 4.9 on hardness if the dimension is not fixed, and the conjectures in Section
  4.
- Remark 2.16, that sections in one chamber of the central arrangement need not be normally
  equivalent, and Remarks 2.9 and 2.10.
- The examples for the pentagon in Sections 2 to 4, and the computations for the permutahedron, the
  Platonic solids and the cross-polytopes in Section 5.

## Sources consulted

- arXiv:2304.14239v1 (full text)
