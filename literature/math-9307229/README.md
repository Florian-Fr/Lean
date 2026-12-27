# A counterexample to Borsuk's conjecture

Jeff Kahn, Gil Kalai, *A counterexample to Borsuk's conjecture*, Bull. Amer. Math. Soc. (N.S.) 29
(1993), no. 1, 60–62.

Source: arXiv:math/9307229 — https://arxiv.org/abs/math/9307229

Formalized in this collection; the authors of the paper were not involved.

K. Borsuk asked in 1933 whether every set of diameter one in d-dimensional space can be divided into
d + 1 parts of smaller diameter. The paper gives finite sets for which about 1.2 to the power √d
parts are needed. Theorem 1, the construction of Section 2, the case of the theorem of Frankl and
Wilson that is used, and the dimensions of Remark 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.BorsukPartition.eventually_rpow_sqrt_le_euclideanBorsukNumber` | proved | For all large d some set of diameter one in ℝ^d cannot be divided into fewer than 1.2^√d parts of smaller diameter. |
| Theorem 1, finite sets | `TopComb.BorsukPartition.eventually_exists_finset_rpow_sqrt_le` | proved | The same bound for covers of a finite set by sets of smaller diameter. |
| Theorem of Frankl and Wilson, n = 4k | `TopComb.BorsukPartition.card_le_two_mul_choose` | proved | For a prime power k, a family of 2k-subsets of a set with 4k elements without two members with exactly k common elements has at most 2 C(4k - 1, k - 1) members. |
| Section 2, the finite set | `TopComb.BorsukPartition.exists_finset_card_le_choose` | proved | A finite set of C(4k - 1, 2k - 1) points whose subsets of smaller diameter have at most C(4k - 1, k - 1) points. |
| Section 2, the lower bound | `TopComb.BorsukPartition.choose_div_le_euclideanBorsukNumber` | proved | The quotient of the paper is a lower bound for the number of parts in dimension C(4k, 2) - 1. |
| Remark 1, d = 1325 | `TopComb.BorsukPartition.lt_euclideanBorsukNumber_1325` | proved | In dimension 1325 more than 1326 parts are needed. |
| Remark 1, d > 2014 | `TopComb.BorsukPartition.add_one_lt_euclideanBorsukNumber_of_lt` | proved | In every dimension d > 2014 more than d + 1 parts are needed. |
| Remark 1, finite sets | `TopComb.BorsukPartition.exists_finset_not_isCoveredBySmaller` | proved | A finite set in ℝ^d that is not covered by d + 1 sets of smaller diameter, for d > 2014 and for 1325 ≤ d ≤ 1560. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BorsukPartition.eventually_rpow_sqrt_le_euclideanBorsukNumber` | [Lean file](../../lib/TopComb/BorsukPartition/Growth.lean) | [Audit](../../lib/Audit/BorsukPartition.lean) |
| `TopComb.BorsukPartition.eventually_exists_finset_rpow_sqrt_le` | [Lean file](../../lib/TopComb/BorsukPartition/Growth.lean) | [Audit](../../lib/Audit/BorsukPartition.lean) |
| `TopComb.BorsukPartition.card_le_two_mul_choose` | [Lean file](../../lib/TopComb/BorsukPartition/FranklWilson.lean) | [Audit](../../lib/Audit/BorsukPartition.lean) |
| `TopComb.BorsukPartition.exists_finset_card_le_choose` | [Lean file](../../lib/TopComb/BorsukPartition/Construction.lean) | [Audit](../../lib/Audit/BorsukPartition.lean) |
| `TopComb.BorsukPartition.choose_div_le_euclideanBorsukNumber` | [Lean file](../../lib/TopComb/BorsukPartition/Construction.lean) | [Audit](../../lib/Audit/BorsukPartition.lean) |
| `TopComb.BorsukPartition.lt_euclideanBorsukNumber_1325` | [Lean file](../../lib/TopComb/BorsukPartition/ExplicitDimensions.lean) | [Audit](../../lib/Audit/BorsukPartition.lean) |
| `TopComb.BorsukPartition.add_one_lt_euclideanBorsukNumber_of_lt` | [Lean file](../../lib/TopComb/BorsukPartition/ExplicitDimensions.lean) | [Audit](../../lib/Audit/BorsukPartition.lean) |
| `TopComb.BorsukPartition.exists_finset_not_isCoveredBySmaller` | [Lean file](../../lib/TopComb/BorsukPartition/ExplicitDimensions.lean) | [Audit](../../lib/Audit/BorsukPartition.lean) |

## Differences from the paper

For d = 1325 the quotient printed in Section 2 gives 781 parts. The Lean proof uses families of sets
through a fixed element, for which the bound of Frankl and Wilson holds without the factor 2; this
gives 1562 parts.

The range 1325 ≤ d ≤ 1560 is an addition.

Explicit estimates of binomial coefficients replace a limit.

Parts are arbitrary sets and may be empty. Borsuk asked for closed parts; the closure of a set has
the same diameter.


## Not formalized

- The theorem of Frankl and Rödl and the bound for the chromatic number of ℝ^d, which are quoted.
- The intermediate bound 1.203^√d for d = C(m, 2) - 1.

## Sources consulted

- arXiv:math/9307229v1 (full text)
