# Complexes of not i-connected graphs

Eric Babson, Anders Björner, Svante Linusson, John Shareshian, Volkmar Welker, *Complexes of not
i-connected graphs*, arXiv preprint (1997).

Source: arXiv:math/9705219 — https://arxiv.org/abs/math/9705219

Formalized in this collection; the authors of the paper were not involved.

The simplicial complexes formed by the graphs on n vertices that are not i-connected. The homotopy
type for i = 2 (Theorem 3.1) and the duality with matchings for i = n − 2 (Proposition 7.1).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.GraphComplexes.nonempty_homotopyEquiv_notConnectedComplex_two` | proved | The complex of the graphs on n ≥ 3 vertices that are not 2-connected is homotopy equivalent to a wedge of (n − 2)! spheres of dimension 2n − 5. For n = 3 this is one sphere of dimension 1. |
| Proposition 7.1, the dual complex | `TopComb.GraphComplexes.dualProperty_boundedDegreeGraphs_one` | proved | The complements of the graphs outside the set of matchings are the graphs that are not (n − 2)-connected, n ≥ 2. This is the combinatorial form of Alexander duality. |
| Proposition 7.1, homology | `TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv` | proved | The reduced homology of the matching complex in degree i is the reduced cohomology of the complex of not (n − 2)-connected graphs in degree C(n, 2) − i − 3, over every commutative ring, for n ≥ 3. |
| Corollary 7.2, connectivity of the matching complex | `TopComb.GraphComplexes.connGE_matchingPre_two_iff` | proved | The matching complex on n ≥ 3 points is k-connected if and only if k ≤ ⌊(n + 1)/3⌋ − 2. The paper cites the sufficiency. With the duality it gives the vanishing in Corollary 7.2. |
| Section 7, torsion | `TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv_zmod` | proved | For n = 3k + 7 vertices the reduced integral cohomology in degree C(n, 2) − k − 4 is ℤ/3. The paper has a table for small n. The general statement on matching complexes is in J. Shareshian and M. Wachs, Torsion in the matching complex and chessboard complex. |
| Proposition 2.1(i) (cited) | `TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex` | proved | The complex of disconnected graphs on n ≥ 3 vertices is homotopy equivalent to a wedge of (n − 1)! spheres of dimension n − 3. The paper includes n = 2, where the complex has only the empty face. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GraphComplexes.nonempty_homotopyEquiv_notConnectedComplex_two` | [Lean file](../../lib/TopComb/GraphComplexes/NotConnected.lean) | [Audit](../../lib/Audit/GraphComplexes.lean) |
| `TopComb.GraphComplexes.dualProperty_boundedDegreeGraphs_one` | [Lean file](../../lib/TopComb/GraphComplexes/BoundedDegree.lean) | [Audit](../../lib/Audit/GraphComplexes.lean) |
| `TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv` | [Lean file](../../lib/TopComb/GraphComplexes/BoundedDegree.lean) | [Audit](../../lib/Audit/GraphComplexes.lean) |
| `TopComb.GraphComplexes.connGE_matchingPre_two_iff` | [Lean file](../../lib/TopComb/GraphComplexes/MatchingTorsion.lean) | [Audit](../../lib/Audit/GraphComplexes.lean) |
| `TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv_zmod` | [Lean file](../../lib/TopComb/GraphComplexes/BoundedDegree.lean) | [Audit](../../lib/Audit/GraphComplexes.lean) |
| `TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex` | [Lean file](../../lib/TopComb/GraphComplexes/Disconnected.lean) | [Audit](../../lib/Audit/GraphComplexes.lean) |

## Differences from the paper

In Lean a simplicial complex consists of nonempty faces. For the duality the empty face is added to
both complexes.

Corollary 7.2 is not a single statement in Lean. It follows from the duality and the connectivity of
the matching complex.


## Not formalized

- Theorem 4.1: the character of the symmetric group on the homology of the complex of not
  2-connected graphs, and Corollary 4.7.
- Sections 5 and 6 on hypergraphs: Theorems 5.3, 5.7, 5.8 and 5.9 and Corollary 5.12, and the
  generating function in Theorem 6.1.
- Theorem 8.1: the generating function of the reduced Euler characteristics for graphs that are not
  (n − 3)-connected.
- Proposition 2.1(ii) on disconnected hypergraphs, due to A. Björner and V. Welker.

## Sources consulted

- https://arxiv.org/abs/math/9705219v1 (full text; Proposition 2.1, Theorems 3.1, 4.1, 5.3, 5.7–5.9,
  6.1 and 8.1, Proposition 7.1, Corollary 7.2)
