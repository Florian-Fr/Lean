# A combinatorial proof of a formula for Betti numbers of a stacked polytope

Suyoung Choi, Jang Soo Kim, *A combinatorial proof of a formula for Betti numbers of a stacked
polytope*, Electronic Journal of Combinatorics 17(1), R9 (2010).

Source: arXiv:0902.2444 — https://arxiv.org/abs/0902.2444

Formalized in this collection; the authors of the paper were not involved.

For the boundary complex of a stacked polytope of dimension d ≥ 3 with n vertices Terai and Hibi
showed that the graded Betti number β_{k-1,k} of the Stanley–Reisner ring is (k - 1) C(n - d, k).
The paper proves this by counting components of induced subgraphs of connected sums. All numbered
statements: Proposition 2.3, Lemma 3.1, Theorems 3.2, 3.5 and 3.9, and Corollaries 3.3, 3.4, 3.6 and
3.7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.9, d ≥ 3 | `TopComb.Polytopes.IsStackedPolytope.specialBetti_eq` | proved | For the boundary complex of a stacked polytope of dimension d ≥ 3 with n vertices b_k = (k - 1) C(n - d, k) for all k. |
| Theorem 3.9, d = 2 | `TopComb.Polytopes.IsStackedPolytope.specialBetti_eq_of_two` | proved | For the boundary complex of a stacked polytope of dimension 2 with n vertices b_n = 0, and b_k = n(k - 1)/(n - k) C(n - 2, k) for k ≠ n. |
| Formula (3) | `TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq` | proved | Over every field and for k ≥ 1 the graded Betti number β_{k-1,k} of the Stanley–Reisner ring of the boundary complex of a stacked polytope of dimension d ≥ 3 with n vertices is (k - 1) C(n - d, k). |
| Formula (3), d = 2 | `TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq_of_two` | proved | In dimension 2 this Betti number is 0 for k = n and n(k - 1)/(n - k) C(n - 2, k) for all other k ≥ 1. |
| Section 1, b_k as a Betti number | `TopComb.MonomialIdeals.gradedBettiNumber_eq_specialBetti` | proved | For every finite simplicial complex, every field and k ≥ 1 the number b_k is the graded Betti number β_{k-1,k} of the Stanley–Reisner ring. |
| Section 2, the 1-skeleton | `TopComb.ComplexSums.specialBetti_eq_oneSkeleton` | proved | A complex and its 1-skeleton have the same numbers b_k. |
| Proposition 2.3 | `TopComb.ComplexSums.IsIteratedConnectedSum.oneSkeleton` | proved | For t ≥ 3 the 1-skeleton of a t-connected sum of simplicial complexes is a t-connected sum of the 1-skeleta. |
| Lemma 3.1 | `TopComb.GraphSums.IsConnectedSum.componentSum_eq` | proved | For a t-connected sum G of graphs with n_1 and n_2 vertices c_k(G) = ∑ (c_i(G_1) C(n_2 - t, k - i) + c_i(G_2) C(n_1 - t, k - i)) - C(n_1 + n_2 - t, k) + C(n_1 + n_2 - 2t, k). |
| Theorem 3.2 | `TopComb.GraphSums.IsConnectedSum.specialBetti_eq` | proved | For a t-connected sum G of graphs with n_1 and n_2 vertices b_k(G) = ∑ (b_i(G_1) C(n_2 - t, k - i) + b_i(G_2) C(n_1 - t, k - i)) + C(n_1 + n_2 - 2t, k). |
| Corollary 3.3 | `TopComb.GraphSums.IsIteratedConnectedSum.specialBetti_eq` | proved | Two t-connected sums of the same graphs have the same numbers b_k. |
| Corollary 3.4 | `TopComb.ComplexSums.IsConnectedSum.specialBetti_eq` | proved | The formula of Theorem 3.2 holds for t-connected sums of simplicial complexes with t ≥ 3. |
| Theorem 3.5 | `TopComb.GraphSums.specialBetti_of_complete` | proved | For a t-connected sum of n complete graphs with t + 1 vertices b_k = (k - 1) C(n, k). |
| Corollary 3.6 (Bruns and Hibi) | `TopComb.GraphSums.specialBetti_of_isTree` | proved | For every tree with n + 1 vertices b_k = (k - 1) C(n, k). |
| Corollary 3.7 (Bruns and Hibi) | `TopComb.GraphSums.specialBetti_of_iso_cycleGraph` | proved | For the n-gon b_n = 0, and b_k = n(k - 1)/(n - k) C(n - 2, k) for k ≠ n. |
| Section 3, attaching a simplex | `TopComb.Polytopes.IsFacetGluing.isConnectedSum` | proved | If two simplicial polytopes of dimension d ≥ 2 fit together along a common facet, the boundary complex of the union is a d-connected sum of the two boundary complexes. |
| Section 3, the boundary complex of a stacked polytope | `TopComb.Polytopes.IsStackedPolytope.exists_isIteratedConnectedSum` | proved | The boundary complex of a stacked polytope of dimension d ≥ 2 with n vertices is a d-connected sum of n - d boundaries of simplices of dimension d. |
| Section 1, points beyond a facet | `TopComb.Polytopes.IsStackedPolytope.convexHull_insert` | proved | For d ≥ 2 the convex hull of a stacked polytope and a point beyond one of its facets is stacked. |
| Section 1, the attached simplex | `TopComb.Polytopes.isSimplicial_union_iff_isFacetGluing` | proved | For a simplicial polytope of dimension at least 2 the conditions on an attached simplex in the definition of stacked polytopes say that the simplex fits together with the polytope along the facet. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.IsStackedPolytope.specialBetti_eq` | [Lean file](../../lib/TopComb/Polytopes/StackedBettiNumbers.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.Polytopes.IsStackedPolytope.specialBetti_eq_of_two` | [Lean file](../../lib/TopComb/Polytopes/StackedBettiNumbers.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq` | [Lean file](../../lib/TopComb/Polytopes/StackedBettiNumbers.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq_of_two` | [Lean file](../../lib/TopComb/Polytopes/StackedBettiNumbers.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.MonomialIdeals.gradedBettiNumber_eq_specialBetti` | [Lean file](../../lib/TopComb/MonomialIdeals/SpecialBettiNumbers.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.ComplexSums.specialBetti_eq_oneSkeleton` | [Lean file](../../lib/TopComb/Simplicial/ConnectedSums.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.ComplexSums.IsIteratedConnectedSum.oneSkeleton` | [Lean file](../../lib/TopComb/Simplicial/ConnectedSums.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.GraphSums.IsConnectedSum.componentSum_eq` | [Lean file](../../lib/TopComb/Graph/ConnectedSums.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.GraphSums.IsConnectedSum.specialBetti_eq` | [Lean file](../../lib/TopComb/Graph/ConnectedSums.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.GraphSums.IsIteratedConnectedSum.specialBetti_eq` | [Lean file](../../lib/TopComb/Graph/ConnectedSums.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.ComplexSums.IsConnectedSum.specialBetti_eq` | [Lean file](../../lib/TopComb/Simplicial/ConnectedSums.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.GraphSums.specialBetti_of_complete` | [Lean file](../../lib/TopComb/Graph/ConnectedSums.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.GraphSums.specialBetti_of_isTree` | [Lean file](../../lib/TopComb/Graph/ConnectedSumsTrees.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.GraphSums.specialBetti_of_iso_cycleGraph` | [Lean file](../../lib/TopComb/Graph/ConnectedSumsTrees.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.Polytopes.IsFacetGluing.isConnectedSum` | [Lean file](../../lib/TopComb/Polytopes/StackedPolytopes.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.Polytopes.IsStackedPolytope.exists_isIteratedConnectedSum` | [Lean file](../../lib/TopComb/Polytopes/StackedPolytopes.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.Polytopes.IsStackedPolytope.convexHull_insert` | [Lean file](../../lib/TopComb/Polytopes/StackedPolytopes.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |
| `TopComb.Polytopes.isSimplicial_union_iff_isFacetGluing` | [Lean file](../../lib/TopComb/Polytopes/StackedPolytopes.lean) | [Audit](../../lib/Audit/StackedPolytopes.lean) |

## Differences from the paper

The definition of stacked polytopes contains the condition that the vertices of a polytope remain
vertices when a simplex is attached to a facet. The paper uses this for the statement that the
boundary complex becomes a connected sum, and does not mention it separately.

Lemma 3.1, Theorem 3.2, Corollary 3.3 and Theorem 3.5 include the case t = 0 of disjoint unions, and
Corollary 3.6 includes the tree with one vertex.

In a connected sum the two vertex sets are embedded into the vertex set of the sum, in place of a
relabeling of one of them.

Graded Betti numbers are dimensions of graded parts of the Koszul homology that computes Tor. The
formula of Hochster is a theorem of the library.

Theorem 3.5 is proved by induction with Theorem 3.2, and not by the comparison with a special
connected sum.


## Not formalized

- Example 2.4 and Remark 3.8, which are side remarks.
- The remaining Betti numbers of stacked polytopes, which Section 1 quotes from Terai and Hibi.

## Sources consulted

- arXiv:0902.2444v1 (full text)
