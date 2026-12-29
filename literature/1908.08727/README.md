# Induced equators in flag spheres

Maria Chudnovsky, Eran Nevo, *Induced equators in flag spheres*, Journal of Combinatorial Theory,
Series A 176 (2020), 105283.

Source: arXiv:1908.08727 — https://arxiv.org/abs/1908.08727

Formalized in this collection; the authors of the paper were not involved.

The paper proposes a combinatorial approach to a strengthening of the conjecture of S. R. Gal on the
γ-vectors of flag homology spheres. It proves a consequence for flag simplicial polytopes: an
inequality between the h-polynomials of the boundary complex and of the links of its vertices, with
equality only for crosspolytopes. The proof uses that the pairs of vertices of a flag homology
sphere that span no edge admit a half-integral perfect matching. Proposition 1.4, Theorems 1.6 and
1.7, Corollary 1.8 and Section 5.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.6, the inequality | `TopComb.LinkInequalities.coeff_sum_link_le_of_isFlag` | proved | For a flag simplicial polytope with n vertices, (1 + t) times the sum of the h-polynomials of the vertex links is at most n times the h-polynomial of the boundary complex, coefficient by coefficient. |
| Theorem 1.6, equality | `TopComb.LinkInequalities.sum_link_eq_iff_of_isFlag` | proved | Equality holds if and only if the boundary complex is isomorphic to that of a crosspolytope. |
| Theorem 1.7 | `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_nonedgeGraph` | proved | The complement of the 1-skeleton of a flag homology sphere has a half-integral perfect matching. |
| Theorem 1.7, second form | `TopComb.LinkInequalities.exists_matching_and_odd_cycles` | proved | The vertices of a flag homology sphere can be partitioned into a matching and odd cycles in the complement of the 1-skeleton. |
| Corollary 1.8 | `TopComb.LinkInequalities.hNumber_le_of_isFlag` | proved | The h-numbers of a flag simplicial polytope of dimension d satisfy (d − i + 1) h_{i−1} + (i + 1) h_{i+1} ≤ h_1 h_i for i ≥ 1. |
| Proposition 1.4 | `TopComb.LinkInequalities.exists_isGammaVector_link_le` | proved | For a complex that arises from the boundary complex of a crosspolytope by subdivisions of edges, the γ-vector of the link of a vertex is nonnegative and at most the γ-vector of the complex. |
| Proposition 1.4, all faces | `TopComb.LinkInequalities.exists_isGammaVector_link_antitone` | proved | For such a complex the γ-vector of the link of a face is at most the γ-vector of the link of each smaller face. |
| Uniqueness of the γ-vector | `TopComb.LinkInequalities.IsGammaVector.eq` | proved | A polynomial has at most one γ-vector with respect to a given degree. |
| The octahedral sphere | `TopComb.LinkInequalities.isCrossPolytopeBoundary_octahedralSphere` | proved | The octahedral sphere on the numbers less than 2n is the boundary complex of a crosspolytope. |
| Lemma 4.1, the inequality | `TopComb.LinkInequalities.coeff_link_add_link_le` | proved | For vertices u and v of a simplicial polytope that span no edge, the h-polynomial of the link of v plus t times that of the link of u is at most the h-polynomial of the boundary complex. |
| Lemma 4.1, equality | `TopComb.LinkInequalities.link_add_link_eq_iff` | proved | Equality holds if and only if every facet contains u or v. |
| Lemma 4.2 | `TopComb.LinkInequalities.exists_disjoint_facet` | proved | Each facet of a flag homology sphere is disjoint from another facet. |
| Lemma 4.3, quoted from Scheinerman and Ullman | `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_card_le` | proved | A finite graph has a half-integral perfect matching if and only if the deletion of any set X of vertices leaves at most \|X\| isolated vertices. |
| Section 4, matchings and odd cycles | `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_cycles` | proved | A finite graph has a half-integral perfect matching if and only if its vertices can be partitioned into a matching and odd cycles. |
| Observation 5.1 | `TopComb.LinkInequalities.HasAdjacentFacets.exists_ne_of_coloring` | proved | In the boundary complex of a balanced polytope each vertex has the same color as another vertex. |
| Section 5, h-polynomials | `TopComb.LinkInequalities.coeff_sum_link_le_of_coloring` | proved | The inequality of Theorem 1.6 holds for balanced simplicial polytopes. |
| Section 5, equality | `TopComb.LinkInequalities.sum_link_eq_iff_of_coloring` | proved | For balanced simplicial polytopes equality holds if and only if the boundary complex is isomorphic to that of a crosspolytope. |
| Section 5, h-numbers | `TopComb.LinkInequalities.hNumber_le_of_coloring` | proved | The inequality of Corollary 1.8 holds for balanced simplicial polytopes. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.LinkInequalities.coeff_sum_link_le_of_isFlag` | [Lean file](../../lib/TopComb/LinkInequalities/LinkSums.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.sum_link_eq_iff_of_isFlag` | [Lean file](../../lib/TopComb/LinkInequalities/LinkSums.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_nonedgeGraph` | [Lean file](../../lib/TopComb/LinkInequalities/NonedgeGraphs.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.exists_matching_and_odd_cycles` | [Lean file](../../lib/TopComb/LinkInequalities/NonedgeGraphs.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.hNumber_le_of_isFlag` | [Lean file](../../lib/TopComb/LinkInequalities/LinkSums.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.exists_isGammaVector_link_le` | [Lean file](../../lib/TopComb/LinkInequalities/GammaVectors.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.exists_isGammaVector_link_antitone` | [Lean file](../../lib/TopComb/LinkInequalities/GammaVectors.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.IsGammaVector.eq` | [Lean file](../../lib/TopComb/LinkInequalities/GammaVectors.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.isCrossPolytopeBoundary_octahedralSphere` | [Lean file](../../lib/TopComb/LinkInequalities/GammaVectors.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.coeff_link_add_link_le` | [Lean file](../../lib/TopComb/LinkInequalities/NonedgeShellings.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.link_add_link_eq_iff` | [Lean file](../../lib/TopComb/LinkInequalities/NonedgeShellings.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.exists_disjoint_facet` | [Lean file](../../lib/TopComb/LinkInequalities/NonedgeGraphs.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_card_le` | [Lean file](../../lib/TopComb/LinkInequalities/HalfIntegralMatchings.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_cycles` | [Lean file](../../lib/TopComb/LinkInequalities/HalfIntegralMatchings.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.HasAdjacentFacets.exists_ne_of_coloring` | [Lean file](../../lib/TopComb/LinkInequalities/NonedgeGraphs.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.coeff_sum_link_le_of_coloring` | [Lean file](../../lib/TopComb/LinkInequalities/LinkSums.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.sum_link_eq_iff_of_coloring` | [Lean file](../../lib/TopComb/LinkInequalities/LinkSums.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |
| `TopComb.LinkInequalities.hNumber_le_of_coloring` | [Lean file](../../lib/TopComb/LinkInequalities/LinkSums.lean) | [Audit](../../lib/Audit/LinkInequalities.lean) |

## Differences from the paper

Homology spheres over a field are the Gorenstein* complexes of the library. The proof of Theorem 1.7
uses only that the complex is pure and that for each vertex of a facet another facet contains the
other vertices of the facet.

Lemma 4.2 is proved without induction on the dimension: a facet with the least number of vertices in
the given facet is disjoint from it.

The partition into a matching and odd cycles is given by a permutation of the vertices whose cycles
have length two or odd length and that moves each vertex to one with which it spans no edge.

Corollary 1.8 is stated for i ≥ 1. For i = 0 both sides are equal to h_1.

Proposition 1.4 is proved for the combinatorial subdivisions of edges, for the links of all faces at
once. The realization of a subdivision by a polytope is not needed.

The equality case for balanced polytopes is not stated in the paper.


## Not formalized

- Propositions 3.1, 3.2 and 3.5 and Corollary 3.3, which relate the link conjecture, the equator
  conjecture and the structure problem of Section 1.
- Theorem 3.7 on equators in flag spheres of dimension two, and Lemma 3.6, which the paper states
  without a proof.
- Lemma 3.4: the family of the subdivisions of crosspolytopes is closed under suspensions and links.
- The conjectures of Section 1, which the paper states as open.

## Sources consulted

- arXiv:1908.08727v1 (full text)
