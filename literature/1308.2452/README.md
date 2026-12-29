# Block partitions of sequences

Imre Bárány, Victor S. Grinberg, *Block partitions of sequences*, arXiv (2013).

Source: arXiv:1308.2452 — https://arxiv.org/abs/1308.2452

Formalized in this collection; the authors of the paper were not involved.

Every finite sequence of numbers between 0 and 1 can be cut into k blocks of consecutive elements
whose sums differ by at most 1. The paper extends this to sequences with negative elements, to
infinite sequences and to more general functions of blocks. Theorems 2.1, 2.4, 3.1, 3.2, 4.1 and
4.2, Corollary 2.6 and Lemmas 2.5 and 4.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.BlockPartitions.exists_blockSum_le_add_one` | proved | A finite sequence of numbers in [0, 1] has, for every k ≥ 1, a partition into k blocks whose sums differ by at most 1. |
| Remark after Theorem 2.1, the constant | `TopComb.BlockPartitions.exists_blockSum_one_add_one_le` | proved | If all n elements are 1 and k does not divide n, then in every partition into k blocks two sums differ by at least 1. |
| Remark after Theorem 2.1, empty blocks | `TopComb.BlockPartitions.lt_succ_of_blockSum_le_add_one` | proved | If the total sum is larger than k - 1 and the block sums differ by at most 1, then no block is empty. |
| Theorem 2.4 | `TopComb.BlockPartitions.exists_blockSum_le_add_one_of_sum_nonneg` | proved | The conclusion of Theorem 2.1 for numbers that are at most 1 and have a nonnegative total sum. |
| Lemma 2.5 | `TopComb.BlockPartitions.exists_blockSum_mem_Icc` | proved | A finite sequence of numbers that are at most 1 and have a nonnegative total sum has a partition into nonempty blocks with sums in [0, 1]. |
| Corollary 2.6 | `TopComb.BlockPartitions.exists_blockSum_le_add_one_of_abs_le_one` | proved | The conclusion of Theorem 2.1 for numbers in [-1, 1]. |
| Theorem 3.1 | `TopComb.BlockPartitions.exists_isBalancedAround` | proved | An infinite sequence of numbers in [0, 1] with divergent sum has, for every x ≥ 0, a partition into blocks with inf b_i ≤ x ≤ sup b_i ≤ inf b_i + 1. |
| Remark before Theorem 3.1 | `TopComb.BlockPartitions.not_isBalancedAround_of_summable` | proved | If the sum converges, there is no such partition for x > 1. |
| Theorem 3.2 | `TopComb.BlockPartitions.exists_isBalancedAround_of_le_one` | proved | The conclusion of Theorem 3.1 for numbers that are at most 1 and whose partial sums are not bounded above. |
| Theorem 4.1 | `TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_one` | proved | For a nonnegative function of blocks that is zero on empty blocks and grows by at most 1 if an element is added, there is a partition into k blocks whose values differ by at most 1. |
| Example after Theorem 4.1 | `TopComb.BlockPartitions.exists_norm_blockSum_le_add_one` | proved | The case of the ℓ_p norms of sums of nonnegative vectors of norm at most 1, for 1 ≤ p ≤ ∞. |
| Theorem 4.2 | `TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_two` | proved | For a nonnegative function of blocks that is zero on empty blocks and changes by at most 1 if an element is added or removed, there is a partition into k blocks whose values differ by at most 2. |
| Theorem 4.2 for norms | `TopComb.BlockPartitions.exists_abs_norm_blockSum_sub_le_two` | proved | For vectors of norm at most 1 in a normed space there is a partition into k blocks such that the norms of the block sums differ by at most 2. |
| Lemma 4.3 | `TopComb.FairDivision.simplex_surjective` | proved | A continuous map of a simplex to itself that maps each face to itself is surjective. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BlockPartitions.exists_blockSum_le_add_one` | [Lean file](../../lib/TopComb/BlockPartitions/Finite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_blockSum_one_add_one_le` | [Lean file](../../lib/TopComb/BlockPartitions/Finite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.lt_succ_of_blockSum_le_add_one` | [Lean file](../../lib/TopComb/BlockPartitions/Finite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_blockSum_le_add_one_of_sum_nonneg` | [Lean file](../../lib/TopComb/BlockPartitions/Finite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_blockSum_mem_Icc` | [Lean file](../../lib/TopComb/BlockPartitions/Finite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_blockSum_le_add_one_of_abs_le_one` | [Lean file](../../lib/TopComb/BlockPartitions/Finite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_isBalancedAround` | [Lean file](../../lib/TopComb/BlockPartitions/Infinite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.not_isBalancedAround_of_summable` | [Lean file](../../lib/TopComb/BlockPartitions/Infinite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_isBalancedAround_of_le_one` | [Lean file](../../lib/TopComb/BlockPartitions/Infinite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_one` | [Lean file](../../lib/TopComb/BlockPartitions/Finite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_norm_blockSum_le_add_one` | [Lean file](../../lib/TopComb/BlockPartitions/Finite.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_isBlockPartition_forall_abs_sub_le_two` | [Lean file](../../lib/TopComb/BlockPartitions/Nonexpanding.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.BlockPartitions.exists_abs_norm_blockSum_sub_le_two` | [Lean file](../../lib/TopComb/BlockPartitions/Nonexpanding.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |
| `TopComb.FairDivision.simplex_surjective` | [Lean file](../../lib/TopComb/FairDivision/Surjectivity.lean) | [Audit](../../lib/Audit/BlockPartitions.lean) |

## Differences from the paper

Theorem 4.1 is proved first, and Theorem 2.1 is a special case. The proof chooses a partition whose
smallest value is as large as possible and does not use the algorithm of the paper.

In Theorems 3.1 and 3.2 the block sums are bounded. The proof of Theorem 3.1 uses no compactness
argument.

In Theorem 4.2 the function is extended to intervals with real end points by a minimum formula in
place of the piecewise linear extension.

Lemma 4.3 assumes that each face is mapped into itself. The proof uses the fixed point theorem of
Brouwer.


## Not formalized

- Proposition 2.3, the bound O(kn³) for the number of steps of the algorithm for Theorem 2.1, and
  Claim 2.2, a step in its analysis.
- The algorithm for Lemma 2.5 in the remark after its proof.
- The example (1/2, 1, …, 1, 1/2) after Theorem 2.1.

## Sources consulted

- arXiv:1308.2452v4 (full text)
