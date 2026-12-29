# Missing faces of neighborly and nearly neighborly polytopes and spheres

Isabella Novik, Hailun Zheng, *Missing faces of neighborly and nearly neighborly polytopes and
spheres*, preprint (2025).

Source: arXiv:2505.20699 — https://arxiv.org/abs/2505.20699

Formalized in this collection; the authors of the paper were not involved.

A missing face of a simplicial complex is a set of vertices that is not a face but all of whose
proper subsets are faces. For every finite simplicial complex and every k ≥ 1 there is a lower bound
for the number of missing faces of dimension k in terms of the numbers of vertices, of faces of
dimension k − 1 and of faces of dimension k. For nearly neighborly Eulerian complexes it becomes a
bound in terms of the numbers of vertices and of faces of dimension k − 1. For every odd k and every
n ≥ 2k + 4, and for k = 2 and n ≥ 9, there is a k-neighborly simplicial polytope of dimension 2k + 1
with n vertices all of whose missing faces have dimension k. The numbers of missing faces of
dimension 3 of 2-neighborly spheres of dimension 4 with n ≥ 9 vertices include all m ≤ binom(n − 5,
2) with m ≠ binom(n − 5, 2) − 1. A neighborly sphere of dimension 2k − 1 can be polytopal only if
the vertex links have a prescribed number of missing faces of dimension k. Theorems 4.3, 5.1, 5.3,
6.2 and 6.3, Corollaries 4.7, 5.2, 5.4, 5.5 and 5.6, Example 4.4, and the polytopes and the sewing
in Section 7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 5.3 | `TopComb.NearlyNeighborly.goodmanBound_le_missingFaceCount` | proved | For every finite simplicial complex with n vertices and every k ≥ 1, the number m_k is at least k²/((k+1)·binom(n, k−1))·f_{k−1}² − (n(k−1) − k(k−2))/(k+1)·f_{k−1} − f_k. |
| Section 5.1, equality in Theorem 5.3 | `TopComb.NearlyNeighborly.goodmanBound_eq_missingFaceCount_iff` | proved | Equality holds if and only if all sets of k − 1 vertices lie in the same number of k-sets that are not faces, and no set of k + 1 vertices contains exactly i such k-sets with 2 ≤ i ≤ k. |
| Section 5.1, example for k = 3 | `TopComb.NearlyNeighborly.fanoComplex_equality` | proved | Equality holds for k = 3 for every complex with seven vertices and all edges in which the sets of three vertices that are not faces are the lines of the Fano plane. |
| Theorem 5.1 | `TopComb.NearlyNeighborly.exists_goodman_eq_iff` | proved | A graph with n vertices and e edges with exactly e(4e − n²)/(3n) triangles exists if and only if e is the number of edges of the Turán graph T_r(n) for a divisor r of n, and this Turán graph is an example. |
| Theorem 5.1, the bound | `TopComb.NearlyNeighborly.goodman_le_card_cliqueFinset` | proved | A graph with n vertices and e edges has at least e(4e − n²)/(3n) triangles. |
| Theorem 5.1, the extremal graphs | `TopComb.NearlyNeighborly.goodman_eq_card_cliqueFinset_iff` | proved | The graphs with equality in this bound are the Turán graphs T_r(n) for the divisors r of n. |
| Corollary 5.2 | `TopComb.NearlyNeighborly.goodman_le_missingFaceCount_two` | proved | The number of missing triangles of a finite simplicial complex is at least f₁(4f₁ − n²)/(3n) − f₂. |
| Corollary 5.4 | `TopComb.NearlyNeighborly.le_missingFaceCount_of_isEulerian` | proved | For d = 2k or d = 2k + 1, a lower bound for the number of missing faces of dimension k of a (k − 1)-neighborly Eulerian complex of dimension d − 1 in terms of n and f_{k−1}. It contains the number of faces of dimension k of the cyclic polytope C(d, n). |
| Section 5.2, the number of k-faces | `TopComb.NearlyNeighborly.faceCount_eq_cyclic_sub` | proved | The number of faces of dimension k of such a complex is that of the cyclic polytope minus a multiple of the number of missing faces of dimension k − 1. |
| Corollary 5.5, d = 4 | `TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_four` | proved | An Eulerian complex of dimension 3 has at least f₁(4f₁ − n²)/(3n) − 2(f₁ − n) missing triangles. |
| Corollary 5.5, d = 5 | `TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_five` | proved | An Eulerian complex of dimension 4 has at least f₁(4f₁ − n²)/(3n) − (4f₁ − 10n + 20) missing triangles. |
| Corollary 5.6, d = 4 | `TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_four` | proved | A flag Eulerian complex of dimension 3 with n vertices has fewer than n²/4 + 3n/2 edges. |
| Corollary 5.6, d = 5 | `TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_five` | proved | A flag Eulerian complex of dimension 4 with n vertices has fewer than n²/4 + 3n edges. |
| Theorem 6.2 | `TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_dim_eq` | proved | For every odd k and n ≥ 2k + 4, and for k = 2 and n ≥ 9, there is a k-neighborly simplicial polytope of dimension 2k + 1 with n vertices all of whose missing faces have k + 1 vertices. |
| Theorem 6.2 for the numbers m_i, and Theorem 6.3 for m = 0 | `TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_eq_zero` | proved | For the same k and n there is a k-neighborly combinatorial sphere of dimension 2k with n vertices and m_i = 0 for all i ≥ 1 different from k. |
| Proposition 7.2, the polytopes | `TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled_momentPoint` | proved | The facets of the hull of the points (p_l, ±e_l), where the p_l are the 2m + 3 vertices of a cyclic polytope of dimension 2m. This hull is the polytope Q_k for k = 2m + 1. |
| Proposition 7.2, the faces | `TopComb.NearlyNeighborly.mem_facesOf_doubledFacets` | proved | For the vertices p_l of a simplicial polytope, a set of the points (p_l, ±e_l) is a face if and only if the points p_l that occur with both signs form a face. |
| Lemma 7.3 | `TopComb.NearlyNeighborly.exists_isSewable_doubled` | proved | The polytope Q_k has a sequence of k pairs of vertices with the conditions of Lemma 7.8. |
| Section 7.2, the polytope with nine vertices | `TopComb.NearlyNeighborly.isSimplicialFacetSystem_ninePoints` | proved | Nine points with integral coordinates in dimension 5 whose hull has the 30 facets listed in the paper. |
| Section 7.2, its missing faces | `TopComb.NearlyNeighborly.hasMissingFacesOfCard_ninePoints` | proved | All missing faces of this polytope are triangles. |
| Section 7.3, its pairs | `TopComb.NearlyNeighborly.isSewable_ninePoints` | proved | The pairs {1, 9} and {3, 6} satisfy the conditions of Lemma 7.8. |
| Lemmas 7.7 and 7.8 | `TopComb.NearlyNeighborly.IsSewable.isBalancedPair` | proved | Under the conditions of Lemma 7.8 the minimal faces that are not in the ball B_k have k + 1 vertices, and those that are not in the ball D_k have k vertices. |
| Lemma 7.6, neighborliness | `TopComb.NearlyNeighborly.IsBalancedPair.isNeighborlyOn` | proved | Then the complex obtained by sewing a new vertex onto D_k is k-neighborly. |
| Lemma 7.6, missing faces | `TopComb.NearlyNeighborly.IsBalancedPair.hasMissingFacesOfCard` | proved | If all missing faces have k + 1 vertices, then this holds after the sewing. |
| Lemma 7.9 | `TopComb.NearlyNeighborly.IsSewable.sew` | proved | After the sewing the conditions of Lemma 7.8 hold for a new sequence of pairs. |
| Corollary 7.10 for polytopes, one step | `TopComb.NearlyNeighborly.exists_isSewable_option` | proved | A simplicial polytope with a sequence of pairs as in Lemma 7.8 gives such a polytope of the same dimension with one more vertex. |
| Corollary 7.10, the new vertex | `TopComb.NearlyNeighborly.exists_beyond` | proved | For the sequence of pairs some point lies beyond the facets in D_k and beneath all other facets. |
| Theorem 6.3 | `TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_three_eq` | proved | For n ≥ 9 and m ≤ binom(n − 5, 2) with m ≠ binom(n − 5, 2) − 1 there is a 2-neighborly combinatorial sphere of dimension 4 with n vertices and exactly m missing faces of dimension 3. |
| Theorem 6.3 for polytopes | `TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_four_eq` | proved | For the same n and m there is a 2-neighborly simplicial polytope of dimension 5 with n vertices whose boundary complex has exactly m missing faces of dimension 3. |
| Theorem 6.3, one sewing step | `TopComb.NearlyNeighborly.ncard_isMissingFour_edgeSew` | proved | If a new vertex is sewn onto the facets that contain an edge {a, b} but not an edge {c, d}, then the number of missing faces with four vertices increases by the number of open triangles after the step. |
| Theorem 6.3, the polytopes of a step | `TopComb.NearlyNeighborly.exists_facetSystem_edgeSew` | proved | The complex after such a step is the boundary complex of a simplicial polytope with one more vertex. |
| Theorem 4.3 | `TopComb.NearlyNeighborly.not_isPolytopal_of_homeomorph_sphere` | proved | Let k ≥ 2, and let K be a k-neighborly triangulation of the sphere of dimension 2k − 1 with n ≥ 2k + 2 vertices. If the number of missing faces of dimension k of some vertex link is not binom(n − k − 3, k − 1), then K is not polytopal. |
| Theorem 4.3 for Eulerian complexes | `TopComb.NearlyNeighborly.not_isPolytopal_of_missingFaceCount_link_ne` | proved | The same statement for complexes in which all links have the Euler characteristics of spheres. |
| Theorem 4.3, the number for polytopal spheres | `TopComb.NearlyNeighborly.missingFaceCount_link_of_isPolytopal` | proved | If K is polytopal, then each vertex link has exactly binom(n − k − 3, k − 1) missing faces of dimension k. |
| Section 4, the missing faces of the link | `TopComb.NearlyNeighborly.Realizes.isMinimalNonFace_link_iff` | proved | For vertices in general position, a set of k + 1 vertices is a missing face of the link of v if and only if it is a face of the hull of the vertices different from v and not a face of the polytope. |
| Corollary 4.7 | `TopComb.NearlyNeighborly.not_isPolytopal_of_forall_card_eq` | proved | Let k ≥ 2 and d = 2k or d = 2k + 1. A k-neighborly Eulerian complex of dimension d − 1 is not polytopal if all missing faces of some vertex link have dimension k − 1. |
| Corollary 4.7, large missing faces | `TopComb.NearlyNeighborly.exists_isMinimalNonFace_link_of_isPolytopal` | proved | If such a complex is polytopal, then every vertex link has a missing face of dimension at least k. |
| Example 4.4 | `TopComb.NearlyNeighborly.not_isPolytopal_grunbaumSreedharan` | proved | The sphere of Grünbaum and Sreedharan, a neighborly sphere of dimension 3 with eight vertices, is not polytopal. |
| Example 4.4, the links | `TopComb.NearlyNeighborly.missingFaceCount_link_grunbaumSreedharan` | proved | The links of two vertices of this sphere have one missing face of dimension 2. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.NearlyNeighborly.goodmanBound_le_missingFaceCount` | [Lean file](../../lib/TopComb/NearlyNeighborly/Goodman.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.goodmanBound_eq_missingFaceCount_iff` | [Lean file](../../lib/TopComb/NearlyNeighborly/Goodman.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.fanoComplex_equality` | [Lean file](../../lib/TopComb/NearlyNeighborly/Triangles.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_goodman_eq_iff` | [Lean file](../../lib/TopComb/NearlyNeighborly/Triangles.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.goodman_le_card_cliqueFinset` | [Lean file](../../lib/TopComb/NearlyNeighborly/Triangles.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.goodman_eq_card_cliqueFinset_iff` | [Lean file](../../lib/TopComb/NearlyNeighborly/Triangles.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.goodman_le_missingFaceCount_two` | [Lean file](../../lib/TopComb/NearlyNeighborly/Triangles.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.le_missingFaceCount_of_isEulerian` | [Lean file](../../lib/TopComb/NearlyNeighborly/Eulerian.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.faceCount_eq_cyclic_sub` | [Lean file](../../lib/TopComb/NearlyNeighborly/Eulerian.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_four` | [Lean file](../../lib/TopComb/NearlyNeighborly/Eulerian.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_five` | [Lean file](../../lib/TopComb/NearlyNeighborly/Eulerian.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_four` | [Lean file](../../lib/TopComb/NearlyNeighborly/Eulerian.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_five` | [Lean file](../../lib/TopComb/NearlyNeighborly/Eulerian.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_dim_eq` | [Lean file](../../lib/TopComb/NearlyNeighborly/NeighborlyFamilies.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_eq_zero` | [Lean file](../../lib/TopComb/NearlyNeighborly/NeighborlyFamilies.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled_momentPoint` | [Lean file](../../lib/TopComb/NearlyNeighborly/NeighborlyFamilies.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.mem_facesOf_doubledFacets` | [Lean file](../../lib/TopComb/NearlyNeighborly/Crosspolytopal.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_isSewable_doubled` | [Lean file](../../lib/TopComb/NearlyNeighborly/Crosspolytopal.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.isSimplicialFacetSystem_ninePoints` | [Lean file](../../lib/TopComb/NearlyNeighborly/NineVertices.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.hasMissingFacesOfCard_ninePoints` | [Lean file](../../lib/TopComb/NearlyNeighborly/NineVertices.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.isSewable_ninePoints` | [Lean file](../../lib/TopComb/NearlyNeighborly/NineVertices.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.IsSewable.isBalancedPair` | [Lean file](../../lib/TopComb/NearlyNeighborly/Sewing.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.IsBalancedPair.isNeighborlyOn` | [Lean file](../../lib/TopComb/NearlyNeighborly/Sewing.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.IsBalancedPair.hasMissingFacesOfCard` | [Lean file](../../lib/TopComb/NearlyNeighborly/Sewing.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.IsSewable.sew` | [Lean file](../../lib/TopComb/NearlyNeighborly/Sewing.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_isSewable_option` | [Lean file](../../lib/TopComb/NearlyNeighborly/SewingPolytopes.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_beyond` | [Lean file](../../lib/TopComb/NearlyNeighborly/SewingPolytopes.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_three_eq` | [Lean file](../../lib/TopComb/NearlyNeighborly/MissingFour.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_four_eq` | [Lean file](../../lib/TopComb/NearlyNeighborly/MissingFour.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.ncard_isMissingFour_edgeSew` | [Lean file](../../lib/TopComb/NearlyNeighborly/EdgeSewing.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_facetSystem_edgeSew` | [Lean file](../../lib/TopComb/NearlyNeighborly/EdgeSewingPolytopes.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.not_isPolytopal_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/NearlyNeighborly/Polytopality.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.not_isPolytopal_of_missingFaceCount_link_ne` | [Lean file](../../lib/TopComb/NearlyNeighborly/Polytopality.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.missingFaceCount_link_of_isPolytopal` | [Lean file](../../lib/TopComb/NearlyNeighborly/Polytopality.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.Realizes.isMinimalNonFace_link_iff` | [Lean file](../../lib/TopComb/NearlyNeighborly/Polytopality.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.not_isPolytopal_of_forall_card_eq` | [Lean file](../../lib/TopComb/NearlyNeighborly/Polytopality.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.exists_isMinimalNonFace_link_of_isPolytopal` | [Lean file](../../lib/TopComb/NearlyNeighborly/Polytopality.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.not_isPolytopal_grunbaumSreedharan` | [Lean file](../../lib/TopComb/NearlyNeighborly/GruenbaumSreedharan.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |
| `TopComb.NearlyNeighborly.missingFaceCount_link_grunbaumSreedharan` | [Lean file](../../lib/TopComb/NearlyNeighborly/GruenbaumSreedharan.lean) | [Audit](../../lib/Audit/NearlyNeighborly.lean) |

## Differences from the paper

Theorem 5.3 holds for every k ≥ 1 and without a condition on the dimension. The paper has k ≥ 2 and
dimension at least k − 1.

The bound of Corollary 5.4 is proved for every k ≥ 1. The number of vertices is written as N + 1,
and the cyclic polytope is the hull of N + 1 points on the moment curve.

Complexes have no empty face, and a missing face has at least one element. The numbers m_k are used
for k ≥ 1.

Theorem 6.2 is stated for all odd k, also for k = 1. The polytopes are subsets of real coordinate
space of dimension 2k + 1.

The conditions of Lemma 7.8 are used in a combinatorial form. The formal proof of Lemmas 7.6 to 7.9
uses only that for a facet W and a vertex v of W another facet contains W without v. It does not use
balls, stackedness or homology.

The polytope Q_k is defined by coordinates. In the paper it is defined by its Gale diagram.

The point beyond the facets of D_k is constructed directly. The paper refers to a result of Shemer.

The coordinates of the polytope with nine vertices are computed from the affine Gale diagram in the
paper, and its facets are checked in Lean.

The formal proof of Theorem 6.3 does not use bistellar flips. It starts with four polytopes with
integral coordinates and sews new vertices along two edges. It gives boundary complexes of polytopes
for all m.

The formal proof of Theorem 4.3 does not use stacked spheres or the generalized lower bound theorem.
It compares the polytope with the hull of the vertices different from v and uses affine relations
between at most 2k + 2 points and the equations of Dehn and Sommerville.


## Not formalized

- The bistellar flips in Definition 6.4 and Proposition 6.5, and the remarks in Section 6.
- Lemma 4.1 in terms of stacked balls, Corollary 4.2, Remark 4.5, and the list of vertex-transitive
  spheres in Example 4.6.
- Section 3: the known upper bounds for the m-numbers and their corollaries.
- Proposition 7.4: the least numbers of vertices of neighborly spheres of dimension 2k all of whose
  missing faces have dimension k.
- Corollary 7.10 for PL spheres that are not polytopal.
- The asymptotic statements after Corollary 5.6, and the questions and conjectures.

## Sources consulted

- arXiv:2505.20699v2 (full text)
