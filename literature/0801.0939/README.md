# On the graph-connectivity of skeleta of convex polytopes

Christos A. Athanasiadis, *On the graph-connectivity of skeleta of convex polytopes*, arXiv (2008).

Source: arXiv:0801.0939 — https://arxiv.org/abs/0801.0939

Formalized in this collection; the authors of the paper were not involved.

For a convex polytope P of dimension d, the graph Gₖ(P) has the faces of dimension k as its
vertices, and two of them are joined if a face of dimension k + 1 contains both. The paper
determines the largest m such that Gₖ(P) is m-connected for all polytopes P of dimension d. The
value is d for k = d − 2 and (k + 1)(d − k) for all other k. For k = 0 this is the theorem of
Balinski. Theorem 1.1 with Propositions 3.1 and 4.1, and the isomorphism with the dual graph of a
skeleton of the normal fan from the abstract.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.SkeletonConnectivity.sharp` | proved | For 0 ≤ k < d, the greatest m such that Gₖ(P) is m-connected for every polytope P of dimension d is d if k = d − 2, and (k + 1)(d − k) otherwise. |
| Theorem 1.1, lower bound | `TopComb.SkeletonConnectivity.lower` | proved | For every polytope P of dimension d and 0 ≤ k < d, the graph Gₖ(P) is d-connected if k = d − 2, and (k + 1)(d − k)-connected otherwise. This contains the lower bounds of Propositions 3.1 and 4.1. |
| Theorem 1.1, upper bound | `TopComb.SkeletonConnectivity.upper` | proved | If Gₖ(P) is m-connected for every polytope P of dimension d, then m is at most the value in Theorem 1.1. |
| Section 1, simplices | `TopComb.SkeletonConnectivity.simplex_upper` | proved | If P is a simplex of dimension d and Gₖ(P) is m-connected for some k < d, then m is at most (k + 1)(d − k). |
| Proposition 3.1, second part | `TopComb.SkeletonConnectivity.bipyramid_upper` | proved | If P is a bipyramid of dimension d ≥ 2 over a simplex and the graph on its faces of dimension d − 2 is m-connected, then m is at most d. |
| Abstract, normal fan | `TopComb.SkeletonConnectivity.dual_iso` | proved | For 0 ≤ k < d, the graph Gₖ(P) is isomorphic to the dual graph of the (d − k)-dimensional skeleton of the normal fan of P. |
| Abstract, dimension of normal cones | `TopComb.SkeletonConnectivity.dimension_normal` | proved | The dimension of a nonempty face of a polytope and the dimension of the span of its normal cone have the dimension of the space as their sum. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SkeletonConnectivity.sharp` | [Lean file](../../lib/TopComb/SkeletonConnectivity/Sharp.lean) | [Audit](../../lib/Audit/SkeletonConnectivity.lean) |
| `TopComb.SkeletonConnectivity.lower` | [Lean file](../../lib/TopComb/SkeletonConnectivity/Lower.lean) | [Audit](../../lib/Audit/SkeletonConnectivity.lean) |
| `TopComb.SkeletonConnectivity.upper` | [Lean file](../../lib/TopComb/SkeletonConnectivity/Sharp.lean) | [Audit](../../lib/Audit/SkeletonConnectivity.lean) |
| `TopComb.SkeletonConnectivity.simplex_upper` | [Lean file](../../lib/TopComb/SkeletonConnectivity/Simplex.lean) | [Audit](../../lib/Audit/SkeletonConnectivity.lean) |
| `TopComb.SkeletonConnectivity.bipyramid_upper` | [Lean file](../../lib/TopComb/SkeletonConnectivity/Bipyramid.lean) | [Audit](../../lib/Audit/SkeletonConnectivity.lean) |
| `TopComb.SkeletonConnectivity.dual_iso` | [Lean file](../../lib/TopComb/SkeletonConnectivity/NormalGraph.lean) | [Audit](../../lib/Audit/SkeletonConnectivity.lean) |
| `TopComb.SkeletonConnectivity.dimension_normal` | [Lean file](../../lib/TopComb/SkeletonConnectivity/NormalDimension.lean) | [Audit](../../lib/Audit/SkeletonConnectivity.lean) |

## Differences from the paper

The case k = d − 2 is covered by the same induction on the dimension and on k as the other cases.
The paper treats it separately, with the edges of the polar polytope and detours around polygons.

For k = d − 2 the example is described directly as a bipyramid over a simplex, from which the facets
of the simplex are removed. The paper describes the polar polytope, a prism over a simplex.

For k ≥ 2, the vertices that lie in too many removed faces are put into one face of dimension less
than k, and the remaining vertices are joined by paths on which a linear functional increases. The
paper bounds the dimension of the affine span of these vertices, treats k = 2 separately, and uses a
form of the theorem of Balinski for vertex sets in an affine subspace of dimension d − 2.

An edge of the polytope is replaced by one remaining face of dimension k, or by two remaining faces
of dimension k in a common face of dimension k + 1. For k ≥ 2 the paper chooses one remaining face
that contains the edge.

The numbers of faces are bounded by a product. The paper uses the binomial coefficients of Lemma
2.1.

The dimension of a cone of the normal fan is counted relative to the smallest cone of the fan, so
that polytopes of smaller dimension than the space are included.


## Not formalized

- Proposition 6.3 on Cohen–Macaulay polyhedral complexes and regular cell complexes, and Conjecture
  6.2.
- Lemma 2.1 on the numbers of faces and the form of the theorem of Balinski in Theorem 2.2 for
  vertex sets in an affine subspace.
- The theorem of Fløystad (Theorem 6.1) and the bounds of Sallee in Remark 1.2, which the paper
  cites.

## Sources consulted

- arXiv:0801.0939v2 (full text)
