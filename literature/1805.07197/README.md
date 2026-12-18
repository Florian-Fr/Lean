# Universality of vector sequences and universality of Tverberg partitions

A. Pór, *Universality of vector sequences and universality of Tverberg partitions*, arXiv preprint
(2018).

Source: arXiv:1805.07197 — https://arxiv.org/abs/1805.07197

Formalized in this collection; the authors of the paper were not involved.

Classifies universal Tverberg partitions and obtains pseudo-geometric subsequences by linear
transformations. Theorem 1.7 in a stronger form for affine general position, the unavoidable-pattern
criterion connected to Theorem 1.6; restricted form of Theorem 1.3.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 (restricted coordinate formulation) | `TopComb.universal` | proved-weaker | Printed: q>1, d>1, full-dimensional vectors in general position. Lean: q≥100, first coordinates positive, every coordinate prefix of size p≤D in general position; obtains an injective linear map on countably many coordinates leaving the tail unchanged and an ordered q-pseudo-geometric subsequence. |
| Theorem 1.6 (unavoidable partitions) | `TopComb.por_iff` | proved | Equates occurrence of a specified color pattern in all sufficiently long sequences satisfying the coordinate-prefix general-position assumptions with the colorful-pattern predicate. This is not the simultaneous statement by itself. |
| Theorems 1.6 and 1.7 | `TopComb.exists_subseq_isColorfulTuple_iff` | proved | From affine general position (any ≤d+1 points affinely independent), extracts m points for which minimal Tverberg tuples are exactly colorful tuples, simultaneously for all r≥1. On subtuples of size (r−1)(d+1)+1 this gives the printed rainbow-partition characterization. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.universal` | [Lean file](../../lib/TopComb/Por/Universal.lean) | [Audit](../../lib/Audit/Convex.lean) |
| `TopComb.por_iff` | [Lean file](../../lib/TopComb/Por/Theorem.lean) | [Audit](../../lib/Audit/Convex.lean) |
| `TopComb.exists_subseq_isColorfulTuple_iff` | [Lean file](../../lib/TopComb/Por/TverbergUniversal.lean) | [Audit](../../lib/Audit/PorUniversality.lean) |

## Differences from the paper

Theorem 1.3 has stronger hypotheses than printed; no wrapper here removes the positivity and
prefix-genericity assumptions, nor q≥100 (the latter could be weakened by monotonicity).

Theorem 1.7 uses affine general position instead of strong general position and all r at once,
classifying minimal tuples.

Theorem 1.3: sequences are maps v : Fin N → ℕ → ℝ, of which the first D ≥ 1 coordinates matter; q ≥
100 covers every q > 1. The conclusion is stronger than q-pseudo-geometric: the subsequence is
ordered and q-increasing (Pór, Section 2). The linear map is an injective linear map of ℕ → ℝ fixing
the coordinates ≥ D.

TopComb.por_iff is a form for one partition at a time (as in Theorem 9.1 of arXiv:2612.02152): a
partition of {0, …, (r−1)(d+1)} into r classes occurs as a Tverberg partition of a subsequence of
every long enough generic sequence if and only if it is rainbow; here generic means that the lifted
vectors (1, xᵢ) satisfy the prefix general position. Positions are numbered from 0.


## Not formalized

- Full hypotheses of Theorem 1.3 as printed are not matched by the audited declaration.
- That the linear map in Theorem 1.3 can be taken lower triangular is not stated.
- Theorem 1.4 (Tverberg's theorem) is recalled in the paper and not listed.

## Sources consulted

- https://arxiv.org/pdf/1805.07197 (v1, Theorems 1.3, 1.6 and 1.7 and Definitions 1.1–1.5)
