# How large part of a graph can be covered by the neighborhoods of k vertices?

János Pach, *How large part of a graph can be covered by the neighborhoods of k vertices?*, preprint
(2026).

Source: arXiv:2604.27639 — https://arxiv.org/abs/2604.27639

Formalized in this collection; the authors of the paper were not involved.

A graph with n vertices and average degree cn has k vertices whose neighborhoods together cover at
least min(1 − (1 − c)^k, √c) n vertices. This answers a question of Simon Griffiths. Random graphs
and cliques with isolated vertices show that the bound is essentially tight. Theorem 1, Lemma 2 and
the two examples of the introduction, which show that the bound is essentially tight.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset` | proved | A graph with n vertices and average degree cn has k vertices, possibly with repetitions, whose neighborhoods together cover at least min(1 − (1 − c)^k, √c) n vertices. |
| Theorem 1, average degree at least cn | `TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset_of_le` | proved | The same bound for c ≥ 0 if the average degree is at least cn. |
| Theorem 1, distinct vertices | `TopComb.NeighborhoodCover.exists_card_eq_and_min_mul_card_le_card_biUnion_neighborFinset` | proved | For k ≤ n the k vertices can be chosen distinct. |
| Lemma 2 | `TopComb.NeighborhoodCover.min_le_add_mul_geom_sum` | proved | The inequality in one variable between the expected size of the union and the bound. |
| Abstract, tightness | `TopComb.NeighborhoodCover.eventually_exists_card_biUnion_neighborFinset_le` | proved | For 0 ≤ c < 1, every k, every ε > 0 and all large n there is a graph with n vertices and average degree between cn and cn + 2/n in which any k neighborhoods cover at most (min(1 − (1 − c)^k, √c) + ε) n vertices. |
| Introduction, first example | `TopComb.NeighborhoodCover.eventually_exists_random_cover_le` | proved | For large n there is a graph with average degree at least cn in which any k neighborhoods cover at most (1 − (1 − c)^k + ε) n vertices. |
| Introduction, second example | `TopComb.NeighborhoodCover.eventually_exists_clique_cover_le` | proved | A clique with about √c n vertices together with isolated vertices has average degree at least cn, and any k neighborhoods cover at most (√c + ε) n vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset` | [Lean file](../../lib/TopComb/Combinatorics/NeighborhoodCover.lean) | [Audit](../../lib/Audit/NeighborhoodCover.lean) |
| `TopComb.NeighborhoodCover.exists_min_mul_card_le_card_biUnion_neighborFinset_of_le` | [Lean file](../../lib/TopComb/Combinatorics/NeighborhoodCover.lean) | [Audit](../../lib/Audit/NeighborhoodCover.lean) |
| `TopComb.NeighborhoodCover.exists_card_eq_and_min_mul_card_le_card_biUnion_neighborFinset` | [Lean file](../../lib/TopComb/Combinatorics/NeighborhoodCover.lean) | [Audit](../../lib/Audit/NeighborhoodCover.lean) |
| `TopComb.NeighborhoodCover.min_le_add_mul_geom_sum` | [Lean file](../../lib/TopComb/Combinatorics/NeighborhoodCover.lean) | [Audit](../../lib/Audit/NeighborhoodCover.lean) |
| `TopComb.NeighborhoodCover.eventually_exists_card_biUnion_neighborFinset_le` | [Lean file](../../lib/TopComb/Combinatorics/NeighborhoodCoverSharp.lean) | [Audit](../../lib/Audit/NeighborhoodCover.lean) |
| `TopComb.NeighborhoodCover.eventually_exists_random_cover_le` | [Lean file](../../lib/TopComb/Combinatorics/NeighborhoodCoverSharp.lean) | [Audit](../../lib/Audit/NeighborhoodCover.lean) |
| `TopComb.NeighborhoodCover.eventually_exists_clique_cover_le` | [Lean file](../../lib/TopComb/Combinatorics/NeighborhoodCoverSharp.lean) | [Audit](../../lib/Audit/NeighborhoodCover.lean) |

## Differences from the paper

The bound in Theorem 1 is taken in the form of the abstract and of the proof, with 1 − (1 − c)^k. In
the display of Theorem 1 the exponent stands after the outer bracket; that expression is c^k and is
not larger.

The graph has at least one vertex, and the number k is arbitrary.

Lemma 2 has a geometric sum in place of the quotient (1 − (1 − s)^(k−1))/s, and its proof does not
use the rule of signs of Descartes.

The first example is stated as the existence of a graph. The probabilities are those of a random
graph with an edge probability slightly larger than c.


## Not formalized

- The remark that the bound of the first example holds for quasi-random graphs.
- The separate averaging argument for regular graphs and k = 2 in the introduction.

## Sources consulted

- arXiv:2604.27639v1 (full text)
