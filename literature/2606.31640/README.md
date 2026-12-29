# A Counterexample to Ziegler's Cross-Polytope Conjecture for Simplicial 0/1-Polytopes

Volker Kaibel, Sebastian Pokutta, *A Counterexample to Ziegler's Cross-Polytope Conjecture for
Simplicial 0/1-Polytopes*, preprint (2026).

Source: arXiv:2606.31640 — https://arxiv.org/abs/2606.31640

Formalized in this collection; the authors of the paper were not involved.

A simplicial 0/1-polytope of dimension d has at most 2d vertices. Ziegler asked whether equality
holds only for crosspolytopes. The paper gives a simplicial 0/1-polytope of dimension 7 with 14
vertices that is not a crosspolytope, and reports an enumeration of all such polytopes in dimension
7. Theorem 3.1, Proposition 2.1, Lemma 4.2, Remarks 3.2 and 3.3, and the five polytopes of Table 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.Polytopes.KaibelPokutta.counterexample_spec` | proved | The convex hull of the 14 printed points of {0,1}^7 is a simplicial 0/1-polytope of dimension 7 with 14 vertices. It is not centrally symmetric, not affinely isomorphic to the crosspolytope and not combinatorially equivalent to it. |
| Question 1.1, answer | `TopComb.Polytopes.KaibelPokutta.exists_simplicial_zeroOne_not_crosspolytope` | proved | There are a dimension d and a simplicial 0/1-polytope of dimension d with 2d vertices that is not centrally symmetric and not affinely isomorphic to the crosspolytope. |
| Question 1.1, equivalence of the two forms | `TopComb.Polytopes.IsZeroOnePolytope.affinelyIsomorphic_crosspolytope_iff_antipode` | proved | A simplicial 0/1-polytope of dimension d ≥ 1 in ℝ^d with 2d vertices is affinely isomorphic to the crosspolytope if and only if 1 - v is a vertex for every vertex v. |
| Proposition 2.1, bound | `TopComb.Polytopes.IsZeroOnePolytope.ncard_extremePoints_le` | proved | A simplicial 0/1-polytope of dimension d ≥ 1 in ℝ^d has at most 2d vertices. |
| Proposition 2.1, equality | `TopComb.Polytopes.IsZeroOnePolytope.coordinate_faces` | proved | With 2d vertices, every hyperplane x_i = 0 or x_i = 1 contains exactly d vertices, and its intersection with the polytope is a facet and a simplex of dimension d - 1. |
| Section 2, barycenter | `TopComb.Polytopes.IsZeroOnePolytope.barycenter_eq` | proved | With 2d vertices, the barycenter of the vertices is the point (1/2, ..., 1/2). |
| Section 2, interior point | `TopComb.Polytopes.IsZeroOnePolytope.half_mem_interior` | proved | With 2d vertices, the point (1/2, ..., 1/2) is an interior point. |
| Section 2, opposite vertices | `TopComb.Polytopes.IsZeroOnePolytope.not_adj_antipode` | proved | With 2d vertices and d ≥ 2, two vertices v and 1 - v are not adjacent. |
| Lemma 4.2 | `TopComb.Polytopes.affinelyIsomorphic_crosspolytope` | proved | A nonempty centrally symmetric polytope of dimension d with exactly 2d vertices is affinely isomorphic to the crosspolytope of dimension d. |
| Theorem 3.1, the vertices without an opposite vertex | `TopComb.Polytopes.KaibelPokutta.antipode_mem_iff` | proved | For exactly the four vertices v_1, v_5, v_6, v_10 the point 1 - v is not a vertex. |
| Section 3, the number of facets | `TopComb.Polytopes.KaibelPokutta.ncard_facets_counterexample` | proved | The polytope has 136 facets. |
| Remark 3.2 | `TopComb.Polytopes.KaibelPokutta.affinelyIsomorphic_crosspolytope_swap` | proved | After the exchange of the fourth coordinates of v_5 and v_6 the convex hull is affinely isomorphic to the crosspolytope of dimension 7. |
| Remark 3.3, the f-vector | `TopComb.Polytopes.KaibelPokutta.fVector_counterexample` | proved | The f-vector is (14, 86, 292, 590, 712, 476, 136). |
| Remark 3.3, the h-vector | `TopComb.Polytopes.KaibelPokutta.hVector_counterexample` | proved | The h-vector is (1, 7, 23, 37, 37, 23, 7, 1). |
| Remark 3.3, opposite pairs | `TopComb.Polytopes.KaibelPokutta.vertices_eq_antipode_iff` | proved | The five printed pairs are the pairs of opposite vertices. |
| Remark 3.3, the graph | `TopComb.Polytopes.KaibelPokutta.graph_counterexample_adj` | proved | Two different vertices are adjacent if and only if they are not opposite. |
| Table 3, the five polytopes | `TopComb.Polytopes.KaibelPokutta.tablePolytope_spec` | proved | Each of the five listed polytopes is a simplicial 0/1-polytope of dimension 7 with 14 vertices that is neither centrally symmetric nor affinely isomorphic to the crosspolytope. |
| Table 3, inequivalence | `TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_tablePolytope_iff` | proved | The five polytopes are pairwise inequivalent under the symmetries of the cube. |
| Table 3, the fourth column | `TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_counterexample` | proved | The polytope of Theorem 3.1 is equivalent to the fourth of the five. |
| Table 2, combinatorial types | `TopComb.Polytopes.KaibelPokutta.nonempty_orderIso_tablePolytope_iff` | proved | The face lattices of the five polytopes form two isomorphism classes, one with the first polytope and one with the other four. |
| Table 2, facets | `TopComb.Polytopes.KaibelPokutta.ncard_facets_tablePolytope` | proved | The first polytope has 144 facets and the other four have 136 facets. |
| Table 2, f-vectors | `TopComb.Polytopes.KaibelPokutta.fVector_tablePolytope` | proved | The f-vectors of the five polytopes are the printed ones. |
| Table 2, h-vectors | `TopComb.Polytopes.KaibelPokutta.hVector_tablePolytope` | proved | The h-vectors of the five polytopes are the printed ones. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.KaibelPokutta.counterexample_spec` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.exists_simplicial_zeroOne_not_crosspolytope` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.IsZeroOnePolytope.affinelyIsomorphic_crosspolytope_iff_antipode` | [Lean file](../../lib/TopComb/Polytopes/SimplicialZeroOnePolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.IsZeroOnePolytope.ncard_extremePoints_le` | [Lean file](../../lib/TopComb/Polytopes/SimplicialZeroOnePolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.IsZeroOnePolytope.coordinate_faces` | [Lean file](../../lib/TopComb/Polytopes/SimplicialZeroOnePolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.IsZeroOnePolytope.barycenter_eq` | [Lean file](../../lib/TopComb/Polytopes/SimplicialZeroOnePolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.IsZeroOnePolytope.half_mem_interior` | [Lean file](../../lib/TopComb/Polytopes/SimplicialZeroOnePolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.IsZeroOnePolytope.not_adj_antipode` | [Lean file](../../lib/TopComb/Polytopes/SimplicialZeroOnePolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.affinelyIsomorphic_crosspolytope` | [Lean file](../../lib/TopComb/Polytopes/CentrallySymmetricCrosspolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.antipode_mem_iff` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.ncard_facets_counterexample` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.affinelyIsomorphic_crosspolytope_swap` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.fVector_counterexample` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.hVector_counterexample` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.vertices_eq_antipode_iff` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.graph_counterexample_adj` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaCounterexample.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.tablePolytope_spec` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaPolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_tablePolytope_iff` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaPolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_counterexample` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaPolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.nonempty_orderIso_tablePolytope_iff` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaTypes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.ncard_facets_tablePolytope` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaPolytopes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.fVector_tablePolytope` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaTypes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |
| `TopComb.Polytopes.KaibelPokutta.hVector_tablePolytope` | [Lean file](../../lib/TopComb/Polytopes/KaibelPokuttaTypes.lean) | [Audit](../../lib/Audit/SimplicialZeroOnePolytopes.lean) |

## Differences from the paper

Proposition 2.1 is stated for 0/1-polytopes, as its proof uses; the printed statement speaks of
polytopes contained in the cube. The bound assumes d ≥ 1.

Lemma 4.2 is stated for nonempty polytopes in arbitrary real normed spaces, where d is the dimension
of the polytope.

The statement that opposite vertices are not adjacent assumes d ≥ 2.

The paper finds the facets by exact enumeration and with polymake. In the formal proof a list of
supporting hyperplanes is a certificate that Lean checks, and the list is complete since every ridge
of a listed facet lies in a second listed facet.

The polytopes are distinguished from the crosspolytope by the number of facets. The f-vector and the
h-vector are computed from the numbers of vertices, edges and facets with the Dehn–Sommerville
equations.


## Not formalized

- The part of Theorem 4.3 (classification) that rests on an exhaustive computer search: that no
  further classes exist in dimension 7, the counts in Table 1, and the positive answer to Question
  1.1 for d ≤ 6.
- The remarks on the affine types of the polytopes V_2 to V_5.
- Table 4 and Remark A.1 on the smallest number of exchanges of coordinates.

## Sources consulted

- arXiv:2606.31640v2 (full text)
