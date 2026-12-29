# On Tverberg partitions

Moshe J. White, *On Tverberg partitions*, Israel Journal of Mathematics 219 (2017), 549-553 (2015).

Source: arXiv:1508.07262 — https://arxiv.org/abs/1508.07262

Formalized in this collection; the authors of the paper were not involved.

For integers a_1, …, a_r ≤ d + 1 with sum n = (d + 1)(r - 1) + 1 there is a set of n points in ℝ^d
such that the parts of each of its Tverberg partitions have the sizes a_1, …, a_r. The set has
exactly ((r - 1)!)^d Tverberg partitions. Theorem 1 and the Proposition on the number of Tverberg
partitions.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 and Proposition | `TopComb.exists_finset_tverbergPartitions_card_parts` | proved | There is a set of n points whose Tverberg partitions into r parts have parts of the sizes a_1, …, a_r, and there are exactly ((r - 1)!)^d of them. |
| Lemma 3.1, Corollaries 3.2 and 3.3 | `TopComb.TverbergSizes.hullsMeet_iff` | proved | A description of all Tverberg partitions of the configuration. |
| Corollary 3.3, sizes | `TopComb.TverbergSizes.IsGood.card_class` | proved | The number of points in every part of such a partition. |
| Proposition, labeled partitions | `TopComb.TverbergSizes.ncard_hullsMeet` | proved | The configuration has r! ((r - 1)!)^d Tverberg partitions with labeled parts. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_finset_tverbergPartitions_card_parts` | [Lean file](../../lib/TopComb/Convex/TverbergPartitionSizes.lean) | [Audit](../../lib/Audit/TverbergPartitionSizes.lean) |
| `TopComb.TverbergSizes.hullsMeet_iff` | [Lean file](../../lib/TopComb/Convex/TverbergPartitionSizes.lean) | [Audit](../../lib/Audit/TverbergPartitionSizes.lean) |
| `TopComb.TverbergSizes.IsGood.card_class` | [Lean file](../../lib/TopComb/Convex/TverbergPartitionSizes.lean) | [Audit](../../lib/Audit/TverbergPartitionSizes.lean) |
| `TopComb.TverbergSizes.ncard_hullsMeet` | [Lean file](../../lib/TopComb/Convex/TverbergPartitionSizes.lean) | [Audit](../../lib/Audit/TverbergPartitionSizes.lean) |

## Differences from the paper

The dimension d is assumed to be at least 1, as the paper implicitly does.


## Not formalized

- The remarks on the necessity of the condition a_i ≤ d + 1 and on point sets in general position.

## Sources consulted

- arXiv:1508.07262v2 (full text)
