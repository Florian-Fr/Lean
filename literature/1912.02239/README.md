# Radon numbers grow linearly

Dömötör Pálvölgyi, *Radon numbers grow linearly*, arXiv (2019).

Source: arXiv:1912.02239 — https://arxiv.org/abs/1912.02239

Formalized in this collection; the authors of the paper were not involved.

The k-th Radon number r_k of a convexity space is the smallest number of points that can always be
divided into k parts whose convex hulls have a common point. If r_2 is finite, r_k is at most a
constant times k, where the constant depends only on r_2. Theorem 1, for sets of points and for
families in which points are repeated.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.AbstractConvexity.exists_radonNumber_le_mul` | proved | There is a function c with r_k ≤ c(r) k for all k ≥ 1 in every convexity space with Radon number at most r. |
| Theorem 1, repeated points | `TopComb.AbstractConvexity.exists_partitionNumber_le_mul` | proved | The same bound for the partition numbers of families in which points can occur more than once. |
| Theorem 1, partitions | `TopComb.AbstractConvexity.exists_partitionBound_mul` | proved | Any c(r) k points can be divided into k parts whose hulls have a common point. |
| Section 2, disjoint sets | `TopComb.exists_pairwiseDisjoint_of_lt_card` | proved | More than k a C(n - 1, a - 1) sets with a elements in a set of n elements include k + 1 pairwise disjoint sets. |
| Theorem 2 (Holmsen and Lee) | `TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le` | proved | The fractional Helly theorem for convexity spaces with bounded Radon number. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AbstractConvexity.exists_radonNumber_le_mul` | [Lean file](../../lib/TopComb/AbstractConvexity/PartitionNumberLinear.lean) | [Audit](../../lib/Audit/PartitionNumberLinear.lean) |
| `TopComb.AbstractConvexity.exists_partitionNumber_le_mul` | [Lean file](../../lib/TopComb/AbstractConvexity/PartitionNumberLinear.lean) | [Audit](../../lib/Audit/PartitionNumberLinear.lean) |
| `TopComb.AbstractConvexity.exists_partitionBound_mul` | [Lean file](../../lib/TopComb/AbstractConvexity/PartitionNumberLinear.lean) | [Audit](../../lib/Audit/PartitionNumberLinear.lean) |
| `TopComb.exists_pairwiseDisjoint_of_lt_card` | [Lean file](../../lib/TopComb/AbstractConvexity/PartitionNumberLinear.lean) | [Audit](../../lib/Audit/PartitionNumberLinear.lean) |
| `TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/FractionalHelly.lean) | [Audit](../../lib/Audit/PartitionNumberLinear.lean) |

## Differences from the paper

The proof uses the selection lemma for convexity spaces in place of Lemma 3: a positive fraction of
the intersecting tuples is enough for the fractional Helly theorem. The constant c(r) is not made
explicit.


## Not formalized

- The bounds for the constants in the proof and the examples in the concluding remarks.

## Sources consulted

- arXiv:1912.02239 (full text)
