# A short proof of a conjecture on the higher connectivity of graph coloring complexes

Alexander Engström, *A short proof of a conjecture on the higher connectivity of graph coloring
complexes*, Proceedings of the American Mathematical Society 134 (2006), 3703–3705.

Source: arXiv:math/0505460 — https://arxiv.org/abs/math/0505460

Formalized in this collection; the authors of the paper were not involved.

The complex Hom(G, K_n) of the colorings of a finite graph G with n colors is (n - d - 2)-connected,
where d is the maximum degree of G. The number d + 1 can be replaced by the largest number of sets
in a partition of the vertices that is obtained by the successive removal of maximal independent
sets. Theorem 2.2, Corollary 2.3, Lemmas 1.2 to 1.4, and Lemma 2.1 in the case that is used in the
proof.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.2 | `TopComb.connGE_hom_completeGraph_of_grundyNumber` | proved | For every finite graph G and every n, the complex Hom(G, K_n) is (n - χ̇(G) - 1)-connected, where χ̇(G) is the maximal number of sets in a covering of G. |
| Corollary 2.3 | `TopComb.connGE_hom_completeGraph` | proved | If d is the maximum degree of G, then Hom(G, K_n) is (n - d - 2)-connected. |
| Lemma 1.2 | `TopComb.grundyNumber_le_maxDegree_add_one` | proved | The number χ̇(G) is at most d + 1. |
| Lemma 1.3 | `TopComb.grundyNumber_induce_le` | proved | If H is an induced subgraph of G, then χ̇(H) ≤ χ̇(G). |
| Lemma 1.4 | `TopComb.grundyNumber_induce_compl_lt` | proved | If I is a maximal independent set of a graph G with at least one vertex, then χ̇(G ∖ I) < χ̇(G). |
| Section 1, χ(G) ≤ χ̇(G) | `TopComb.chromaticNumber_le_grundyNumber` | proved | The chromatic number is at most χ̇(G). |
| Lemma 2.1 for the empty set I' | `TopComb.nonempty_homotopyEquiv_lastColorIn` | proved | For an independent set I, the complex of the cells of Hom(G, K_{n+1}) in which the last color is used only in I is homotopy equivalent to Hom(G ∖ I, K_n). |
| Coverings and first-fit colorings | `TopComb.IsGreedyCovering.exists_isFirstFitOn` | proved | A covering corresponds to a coloring in which every vertex of color i has neighbors of all colors j < i. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.connGE_hom_completeGraph_of_grundyNumber` | [Lean file](../../lib/TopComb/Hom/CompleteTarget.lean) | [Audit](../../lib/Audit/HomCompleteTarget.lean) |
| `TopComb.connGE_hom_completeGraph` | [Lean file](../../lib/TopComb/Hom/CompleteTarget.lean) | [Audit](../../lib/Audit/HomCompleteTarget.lean) |
| `TopComb.grundyNumber_le_maxDegree_add_one` | [Lean file](../../lib/TopComb/Hom/GrundyNumber.lean) | [Audit](../../lib/Audit/HomCompleteTarget.lean) |
| `TopComb.grundyNumber_induce_le` | [Lean file](../../lib/TopComb/Hom/GrundyNumber.lean) | [Audit](../../lib/Audit/HomCompleteTarget.lean) |
| `TopComb.grundyNumber_induce_compl_lt` | [Lean file](../../lib/TopComb/Hom/GrundyNumber.lean) | [Audit](../../lib/Audit/HomCompleteTarget.lean) |
| `TopComb.chromaticNumber_le_grundyNumber` | [Lean file](../../lib/TopComb/Hom/GrundyNumber.lean) | [Audit](../../lib/Audit/HomCompleteTarget.lean) |
| `TopComb.nonempty_homotopyEquiv_lastColorIn` | [Lean file](../../lib/TopComb/Hom/CompleteTarget.lean) | [Audit](../../lib/Audit/HomCompleteTarget.lean) |
| `TopComb.IsGreedyCovering.exists_isFirstFitOn` | [Lean file](../../lib/TopComb/Hom/GrundyNumber.lean) | [Audit](../../lib/Audit/HomCompleteTarget.lean) |

## Differences from the paper

The number χ̇(G) is known as the Grundy number of G and has this name in the library.

In Lemma 1.4 the graph has at least one vertex. For the graph without vertices both numbers are 0.

The space Hom(G, K_n) is the space of families of probability vectors with supports in the cells. It
is homeomorphic to the order complex of the poset of cells.

The induction in the proof of Theorem 2.2 is on n alone. The nerve lemma is used in the form with (m
- t + 1)-connected intersections of t sets.


## Not formalized

- Lemma 2.1 is proved for the empty set I' and as a homotopy equivalence. This is the case that the
  proof of Theorem 2.2 uses. The collapse for general I' is left out.

## Sources consulted

- arXiv:math/0505460v1 (full text)
