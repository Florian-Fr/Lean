# Asymptotically sharp bounds for the number of Tverberg partitions

Aleksey Lopez, Pablo Soberón, *Asymptotically sharp bounds for the number of Tverberg partitions*,
preprint (2026).

Source: arXiv:2612.22686 — https://arxiv.org/abs/2612.22686

Formalized in this collection; the authors of the paper were not involved.

Sierksma conjectured that (r - 1)(d + 1) + 1 points in d-dimensional space have at least ((r -
1)!)^d Tverberg partitions into r parts. A lower bound is proved that differs from this number only
by a factor exponential in dr. An application is a point in many simplices. The case of a prime
number of parts, and Theorem 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 1, prime numbers | `TopComb.TverbergNumbers.div_four_pow_div_factorial_le_ncard_tverbergPartitions` | proved-weaker | For a prime number p of parts and n = (d + 1)(p - 1) there are at least (p/4)^n/(p - 1)! Tverberg partitions of a continuous map. The paper has all prime powers. |
| Proposition 1, prime numbers, another constant | `TopComb.TverbergNumbers.div_pi_pow_div_factorial_le_ncard_tverbergPartitions` | proved-weaker | The same with π in place of 4. |
| Theorem 1, prime numbers | `TopComb.TverbergNumbers.factorial_pow_mul_exp_le_ncard_tverbergPartitions` | proved-weaker | At least ((p - 1)!)^d exp(-(2 log 4) d p) partitions. The paper has all prime powers for continuous maps and all numbers of parts for affine maps. |
| Theorem 2 | `TopComb.TverbergNumbers.exists_div_four_mul_choose_le` | proved | For a continuous map of a simplex with N vertices to ℝ^d some point lies in the images of at least (d + 1)!/(4^(d+1) (d + 1)^(d+1)) · C(N, d + 1) of the d-faces. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TverbergNumbers.div_four_pow_div_factorial_le_ncard_tverbergPartitions` | [Lean file](../../lib/TopComb/TverbergNumbers/CountPrime.lean) | [Audit](../../lib/Audit/TverbergPartitionCount.lean) |
| `TopComb.TverbergNumbers.div_pi_pow_div_factorial_le_ncard_tverbergPartitions` | [Lean file](../../lib/TopComb/TverbergNumbers/CountPrime.lean) | [Audit](../../lib/Audit/TverbergPartitionCount.lean) |
| `TopComb.TverbergNumbers.factorial_pow_mul_exp_le_ncard_tverbergPartitions` | [Lean file](../../lib/TopComb/TverbergNumbers/CountPrime.lean) | [Audit](../../lib/Audit/TverbergPartitionCount.lean) |
| `TopComb.TverbergNumbers.exists_div_four_mul_choose_le` | [Lean file](../../lib/TopComb/TverbergNumbers/SelectionLemma.lean) | [Audit](../../lib/Audit/TverbergPartitionCount.lean) |

## Differences from the paper

The constants are explicit.

The proof uses a pairing of cocycles and cycles, in place of degrees and Euler classes.


## Not formalized

- Prime powers and affine maps with an arbitrary number of parts in Theorem 1; Propositions 2 and 3;
  Theorem 4.

## Sources consulted

- arXiv:2612.22686v1 (full text)
