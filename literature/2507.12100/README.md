# Matroids are Equitable

Hannaneh Akrami, Siyue Liu, Roshan Raj, László A. Végh, *Matroids are Equitable*, preprint (2025).

Source: arXiv:2507.12100 — https://arxiv.org/abs/2507.12100

Formalized in this collection; the authors of the paper were not involved.

If the ground set of a matroid is the disjoint union of k bases, then for every subset S there is a
partition into k bases each of which contains ⌊|S|/k⌋ or ⌈|S|/k⌉ elements of S. For two disjoint
sets the numbers of elements can be balanced up to one and up to two. The results give partitions of
goods into bases that are fair for several agents with additive valuations. The existence statements
of Theorems 1.1, 1.4, 1.9, 1.12 and 4.1, Corollaries 1.2, 1.8, 1.11 and 5.2 and Example 4.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.EquitableBases.exists_partition_floor_le_ncard_inter_le_ceil` | proved | If the ground set is the disjoint union of k bases, then for every subset S there is a partition into k bases each of which has at least ⌊\|S\|/k⌋ and at most ⌈\|S\|/k⌉ elements in S. |
| Theorem 1.1, unions of bases | `TopComb.EquitableBases.IsBasePartition.exists_floor_le_ncard_inter_le_ceil` | proved | The same statement for any set that is a union of finitely many disjoint bases. |
| Corollary 1.2 | `TopComb.EquitableBases.exists_two_bases_two_sets` | proved | The numbers of elements of two disjoint sets in the first of two complementary bases, in three cases according to parity. |
| Theorem 1.4 | `TopComb.EquitableBases.exists_exchangeable_set` | proved | If the basis B₂ has more elements in S than the disjoint basis B₁, then there are t in B₁ outside of S and a subset X of S ∪ {t} that contains t, such that the symmetric differences of both bases with X are bases. |
| Theorem 4.1 | `TopComb.EquitableBases.exists_partition_two_sets` | proved | For two disjoint sets there is a partition into bases with the three inequalities for the differences of the numbers of elements. |
| Theorem 4.1, second part | `TopComb.EquitableBases.exists_pairs_of_abs_sub_le` | proved | The three inequalities restrict the pairs of numbers to one of two lists with three and with four pairs. |
| Example 4.3 | `TopComb.EquitableBases.completeGraph_four_two_sets` | proved | The edges of the complete graph with four vertices can be partitioned into two spanning trees, but not such that the first tree contains exactly one edge from each of two given perfect matchings. |
| Corollary 1.8 | `TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_binary` | proved | For a common additive valuation with values in {0, 1} there is a partition into bases that is envy-free up to one good. |
| Theorem 1.9 | `TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_three_values` | proved | For a common additive valuation with at most three nonnegative values there is a partition into bases that is envy-free up to one good. |
| Corollary 5.2 | `TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_two_agents` | proved | For two agents with additive valuations, each with at most three nonnegative values, there is a partition into bases that is envy-free up to one good. |
| Corollary 1.11 | `TopComb.EquitableBases.IsBasePartition.maximinShare_eq_floor` | proved | For an additive valuation with values in {0, 1} the maximin share is ⌊v(E)/n⌋. |
| Maximin share for two values | `TopComb.EquitableBases.IsBasePartition.maximinShare_eq` | proved | A formula for the maximin share for an additive valuation with two values. |
| Theorem 1.12 | `TopComb.EquitableBases.IsBasePartition.exists_maximinShare_le` | proved | If every agent has an additive valuation with at most two values, then there is a partition into bases such that every agent receives at least the maximin share. |
| Sets for the agents | `TopComb.EquitableBases.IsBasePartition.exists_forall_div_le` | proved | For given sets S_i there is a partition into n bases such that the i-th basis has at least ⌊\|S_i\|/n⌋ elements in S_i. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.EquitableBases.exists_partition_floor_le_ncard_inter_le_ceil` | [Lean file](../../lib/TopComb/EquitableBases/Partitions.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.IsBasePartition.exists_floor_le_ncard_inter_le_ceil` | [Lean file](../../lib/TopComb/EquitableBases/Partitions.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.exists_two_bases_two_sets` | [Lean file](../../lib/TopComb/EquitableBases/Partitions.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.exists_exchangeable_set` | [Lean file](../../lib/TopComb/EquitableBases/Exchange.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.exists_partition_two_sets` | [Lean file](../../lib/TopComb/EquitableBases/Partitions.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.exists_pairs_of_abs_sub_le` | [Lean file](../../lib/TopComb/EquitableBases/Partitions.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.completeGraph_four_two_sets` | [Lean file](../../lib/TopComb/EquitableBases/CompleteGraphFour.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_binary` | [Lean file](../../lib/TopComb/EquitableBases/FairDivision.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_three_values` | [Lean file](../../lib/TopComb/EquitableBases/FairDivision.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.IsBasePartition.exists_isEF1_of_two_agents` | [Lean file](../../lib/TopComb/EquitableBases/FairDivision.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.IsBasePartition.maximinShare_eq_floor` | [Lean file](../../lib/TopComb/EquitableBases/FairDivision.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.IsBasePartition.maximinShare_eq` | [Lean file](../../lib/TopComb/EquitableBases/FairDivision.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.IsBasePartition.exists_maximinShare_le` | [Lean file](../../lib/TopComb/EquitableBases/FairDivision.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |
| `TopComb.EquitableBases.IsBasePartition.exists_forall_div_le` | [Lean file](../../lib/TopComb/EquitableBases/FairDivision.lean) | [Audit](../../lib/Audit/EquitableBases.lean) |

## Differences from the paper

The partitions are proved to exist. The statements in Theorems 1.1 and 1.4 that they can be found in
polynomial time are not formalized.

The matroid has finite rank, and the set that is partitioned can be any union of finitely many
disjoint bases.

The proof of Theorem 1.9 minimizes the sum of the squares of the values of the bundles and does not
use Theorem 4.1.

Theorem 1.12 is proved by induction on the number of agents with the theorem of Hall. The two values
may be arbitrary real numbers and may depend on the agent.


## Not formalized

- The algorithms and their running times are not formalized.
- The conjectures of the paper and their relations to each other and to the results are not
  formalized. This includes the appendix on a conjecture of Gabow.

## Sources consulted

- arXiv:2507.12100v2 (full text)
