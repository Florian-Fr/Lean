# Asymptotic Equivalence of Hadwiger's Conjecture and its Odd Minor-Variant

Raphael Steiner, *Asymptotic Equivalence of Hadwiger's Conjecture and its Odd Minor-Variant*, arXiv
(2021).

Source: arXiv:2109.02302 — https://arxiv.org/abs/2109.02302

Formalized in this collection; the authors of the paper were not involved.

If every graph without a K_t minor has a proper coloring with f(t) colors, then every graph without
an odd K_t minor has a proper coloring with 2f(t) colors. Theorem 2 and Lemma 4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.OddMinors.colorable_two_mul_of_not_hasOddCompleteMinor` | proved | If every finite graph without a K_t minor is f-colorable, then every finite graph without an odd K_t minor is 2f-colorable. |
| Lemma 4 | `TopComb.OddMinors.exists_bipartite_partition` | proved | The vertices of a finite graph are divided into sets that induce connected bipartite graphs, such that between any two of them there is no edge, or some vertex of the later set is adjacent to both sides of the earlier one. |
| Proof of Theorem 2 | `TopComb.OddMinors.exists_quotient_graph` | proved | For every finite graph G there is a graph H such that a K_t minor of H gives an odd K_t minor of G, and such that G is 2f-colorable if H is f-colorable. |
| Definition of K_t minors | `TopComb.OddMinors.isMinorOf_top_iff_exists_trees` | proved | The definitions of a K_t minor with trees and with connected branch sets are equivalent. |
| Odd minors are minors | `TopComb.OddMinors.HasOddCompleteMinor.isMinorOf` | proved | A graph with an odd K_t minor has a K_t minor. |
| Example, complete graphs | `TopComb.OddMinors.hasOddCompleteMinor_top` | proved | The complete graph K_t has an odd K_t minor. |
| Example, bipartite graphs | `TopComb.OddMinors.not_hasOddCompleteMinor_three_of_colorable_two` | proved | A bipartite graph has no odd K_3 minor. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OddMinors.colorable_two_mul_of_not_hasOddCompleteMinor` | [Lean file](../../lib/TopComb/Combinatorics/OddCompleteMinors.lean) | [Audit](../../lib/Audit/OddCompleteMinors.lean) |
| `TopComb.OddMinors.exists_bipartite_partition` | [Lean file](../../lib/TopComb/Combinatorics/OddCompleteMinors.lean) | [Audit](../../lib/Audit/OddCompleteMinors.lean) |
| `TopComb.OddMinors.exists_quotient_graph` | [Lean file](../../lib/TopComb/Combinatorics/OddCompleteMinors.lean) | [Audit](../../lib/Audit/OddCompleteMinors.lean) |
| `TopComb.OddMinors.isMinorOf_top_iff_exists_trees` | [Lean file](../../lib/TopComb/Combinatorics/OddCompleteMinors.lean) | [Audit](../../lib/Audit/OddCompleteMinors.lean) |
| `TopComb.OddMinors.HasOddCompleteMinor.isMinorOf` | [Lean file](../../lib/TopComb/Combinatorics/OddCompleteMinors.lean) | [Audit](../../lib/Audit/OddCompleteMinors.lean) |
| `TopComb.OddMinors.hasOddCompleteMinor_top` | [Lean file](../../lib/TopComb/Combinatorics/OddCompleteMinors.lean) | [Audit](../../lib/Audit/OddCompleteMinors.lean) |
| `TopComb.OddMinors.not_hasOddCompleteMinor_three_of_colorable_two` | [Lean file](../../lib/TopComb/Combinatorics/OddCompleteMinors.lean) | [Audit](../../lib/Audit/OddCompleteMinors.lean) |

## Differences from the paper

All graphs are finite.

In the definition of a (possibly odd) K_t minor, any two trees are joined by at least one edge of
the required kind. Choosing one edge for each pair gives the K_t-expansion of the paper.

The formal proof uses the 2-coloring of the pieces for the whole graph. The trees are spanning trees
of the graph of the bichromatic edges.


## Not formalized

- Corollary 3, the bound O(t log log t) for graphs without an odd K_t minor, rests on Theorem 1, a
  cited theorem of Delcourt and Postle, and is not formalized.

## Sources consulted

- arXiv:2109.02302v1 (full text)
