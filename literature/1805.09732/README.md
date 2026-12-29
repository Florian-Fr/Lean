# Rainbow fractional matchings

Ron Aharoni, Ron Holzman, Zilin Jiang, *Rainbow fractional matchings*, Combinatorica 39 (2019), no.
6, 1191–1202.

Source: arXiv:1805.09732 — https://arxiv.org/abs/1805.09732

Formalized in this collection; the authors of the paper were not involved.

A fractional matching gives nonnegative weights to the edges of a hypergraph such that the total
weight at every vertex is at most 1. If rn sets of edges of size r each support a fractional
matching of size n, then one can choose edges from different sets that support a fractional matching
of size n. For r-partite hypergraphs and an integer n already rn − r + 1 sets suffice. Theorems 1.4
to 1.7, Theorem 1.2 as a consequence, and the case of perfect fractional matchings.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.6 | `TopComb.RainbowFractional.uniform` | proved | Let r ≥ 2 and let n > 0 be a real number. If at least rn finite sets of edges of size r each support a fractional matching of size n, then some rainbow set of edges supports a fractional matching of size n. |
| Theorem 1.7 | `TopComb.RainbowFractional.partite` | proved | For r-partite hypergraphs and an integer n ≥ 1 already rn − r + 1 sets of edges suffice. |
| Theorem 1.5 | `TopComb.RainbowFractional.graph` | proved | For arbitrary graphs and n > 0 at least 2n sets of edges suffice. |
| Theorem 1.4 | `TopComb.RainbowFractional.bipartite` | proved | For bipartite graphs and an integer n ≥ 1 already 2n − 1 sets of edges suffice. |
| Theorem 1.2 | `TopComb.RainbowFractional.integral` | proved | Among 2n − 1 matchings of size at least n in a bipartite graph there is a rainbow matching of size n. This is a theorem of Aharoni and Berger. |
| Section 1, perfect fractional matchings | `TopComb.RainbowFractional.perfect` | proved | If the r parts have n ≥ 1 vertices each and rn − r + 1 sets of edges each have a perfect fractional matching, then there is a rainbow perfect fractional matching. |
| Proof of Theorems 1.6 and 1.7 | `TopComb.RainbowFractional.select` | proved | A choice of one edge per color with weights of total size n satisfies all vertex capacities, if every color has a cheap edge for every nonnegative linear cost and fewer vertices than colors can have a load above one. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RainbowFractional.uniform` | [Lean file](../../lib/TopComb/RainbowFractional/Uniform.lean) | [Audit](../../lib/Audit/RainbowFractional.lean) |
| `TopComb.RainbowFractional.partite` | [Lean file](../../lib/TopComb/RainbowFractional/Uniform.lean) | [Audit](../../lib/Audit/RainbowFractional.lean) |
| `TopComb.RainbowFractional.graph` | [Lean file](../../lib/TopComb/RainbowFractional/Uniform.lean) | [Audit](../../lib/Audit/RainbowFractional.lean) |
| `TopComb.RainbowFractional.bipartite` | [Lean file](../../lib/TopComb/RainbowFractional/Uniform.lean) | [Audit](../../lib/Audit/RainbowFractional.lean) |
| `TopComb.RainbowFractional.integral` | [Lean file](../../lib/TopComb/RainbowFractional/Integral.lean) | [Audit](../../lib/Audit/RainbowFractional.lean) |
| `TopComb.RainbowFractional.perfect` | [Lean file](../../lib/TopComb/RainbowFractional/Perfect.lean) | [Audit](../../lib/Audit/RainbowFractional.lean) |
| `TopComb.RainbowFractional.select` | [Lean file](../../lib/TopComb/RainbowFractional/Selection.lean) | [Audit](../../lib/Audit/RainbowFractional.lean) |

## Differences from the paper

The proof is different. The paper shows that the sets of edges without a fractional matching of size
n form a collapsible complex and applies a theorem of Kalai and Meshulam on complexes and matroids.
The formal proof minimizes the sum of the squares of the excess loads over all choices of one edge
per color with weights of total size n.

In both proofs the last step counts the vertices whose constraint is tight, with the bound rn for
uniform and r(n − 1) for r-partite hypergraphs.

Theorems 1.5 and 1.6 are formalized for all real numbers n > 0. The paper states Theorem 1.6 for
rational n, and Theorem 1.5 for integers and half-integers.

Edges are labels with a finite set of vertices, so that parallel edges are allowed. The number of
sets of edges may be larger than the printed one.

Theorems 1.4 and 1.2 follow from Theorem 1.7 with r = 2 and the theorem of König, as in the paper.


## Not formalized

- Theorem 3.1 on the collapsibility of the complex of the sets of edges without a fractional
  matching of size n, and Theorem 3.2, its form with weights.
- Proposition 2.1 on complexes in which vertices are repeated.
- The examples after Theorems 1.5, 1.6 and 1.7 that show that the numbers of sets are best possible.
- The remark after Theorem 1.6 that rn rounded down could suffice.

## Sources consulted

- arXiv:1805.09732v2 (full text)
