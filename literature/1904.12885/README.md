# On almost k-covers of hypercubes

Alexander Clifton, Hao Huang, *On almost k-covers of hypercubes*, arXiv (2019).

Source: arXiv:1904.12885 — https://arxiv.org/abs/1904.12885

Formalized in this collection; the authors of the paper were not involved.

An almost k-cover of the n-cube is a family of affine hyperplanes, with repetitions, that covers
every vertex except the origin at least k times and does not cover the origin. The paper shows that
the least size is n + 3 for k = 3 and n ≥ 2, and gives bounds for k ≥ 4. The fractional version has
the optimum (1 + 1/2 + ⋯ + 1/n)k. This also gives the asymptotic value of the integral version for
fixed n. Theorems 1.1, 1.2, 1.3, 2.2, 2.3 and 3.4, both parts of Lemma 3.1, the values for k = 1 and
k = 2 from the introduction, and the remark on equality in Theorem 1.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorems 1.1 and 2.2 | `TopComb.AlmostCovers.minimum_three` | proved | For n ≥ 2 the least size of an almost 3-cover of the n-cube is n + 3. |
| Theorem 1.1, higher multiplicities | `TopComb.AlmostCovers.minimum_bounds` | proved | For n ≥ 3 and k ≥ 4 the least size of an almost k-cover lies between n + k + 1 and n + k(k − 1)/2. |
| Theorem 1.2, fractional covers | `TopComb.AlmostCovers.fractional_minimum` | proved | The least total weight of a fractional almost k-cover of the n-cube is (1 + 1/2 + ⋯ + 1/n)k, and it is attained. |
| Theorem 1.2, asymptotic value | `TopComb.AlmostCovers.harmonic_limit` | proved | For fixed n the least size of an almost k-cover divided by k tends to 1 + 1/2 + ⋯ + 1/n. |
| Theorem 1.3 | `TopComb.AlmostCovers.subset_sum` | proved | For real numbers a₁, …, aₙ the sum of 1/(\|S\|·C(n, \|S\|)) over all sets S of indices with sum 1 is at most 1. |
| Theorem 1.3, second form | `TopComb.AlmostCovers.layer_sum` | proved | The same inequality with the sets grouped by their number of elements. |
| Section 1, equality in Theorem 1.3 | `TopComb.AlmostCovers.binary_equality` | proved | Equality holds if the numbers are 0 or 1 and not all of them are 0. |
| Theorem 2.3 | `TopComb.AlmostCovers.minimum_four` | proved | For n ≥ 3 the least size of an almost 4-cover is n + 5 or n + 6, and it is n + 5 for n ≤ 5. |
| Theorem 2.2, lower bound | `TopComb.AlmostCovers.lower_three` | proved | For n ≥ 2 an almost 3-cover has at least n + 3 hyperplanes. |
| Theorem 2.3, lower bound | `TopComb.AlmostCovers.lower_four` | proved | For n ≥ 3 an almost 4-cover has at least n + 5 hyperplanes. |
| Section 2, step for the lower bounds | `TopComb.AlmostCovers.isolated_degree` | proved | An interpolation formula for the value at the origin gives a lower bound on the number of factors of a product of linear equations that vanishes to a given order at the other vertices. |
| Lemma 3.1(ii) | `TopComb.AlmostCovers.integral_exact` | proved | If k is divisible by n times the least common multiple of the binomial coefficients C(n − 1, i), then the least size of an almost k-cover is (1 + 1/2 + ⋯ + 1/n)k. |
| Section 3, lower bound for fractional covers | `TopComb.AlmostCovers.Fractional.lower` | proved | Every fractional almost k-cover has total weight at least (1 + 1/2 + ⋯ + 1/n)k. |
| Section 3, lower bound for integral covers | `TopComb.AlmostCovers.integral_lower` | proved | The least size of an almost k-cover is at least (1 + 1/2 + ⋯ + 1/n)k. |
| Section 3, upper bound for integral covers | `TopComb.AlmostCovers.integral_upper` | proved | The least size of an almost k-cover is at most (1 + 1/2 + ⋯ + 1/n)k + 2ⁿ. |
| Theorem 3.4(i) | `TopComb.AlmostCovers.two_cube` | proved | For k ≥ 1 the least size of an almost k-cover of the square is 3k/2, rounded up. |
| Theorem 3.4(ii) | `TopComb.AlmostCovers.three_cube` | proved | For k ≥ 2 the least size of an almost k-cover of the 3-cube is 11k/6, rounded up. |
| Section 1, k = 1 (Alon and Füredi) | `TopComb.AlmostCovers.minimum_one` | proved | The least size of an almost 1-cover of the n-cube is n. This contains the value 3 for n = 3 in Theorem 3.4(ii). |
| Section 1, k = 2 | `TopComb.AlmostCovers.minimum_two` | proved | For n ≥ 1 the least size of an almost 2-cover is n + 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AlmostCovers.minimum_three` | [Lean file](../../lib/TopComb/AlmostCovers/Integral.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.minimum_bounds` | [Lean file](../../lib/TopComb/AlmostCovers/Integral.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.fractional_minimum` | [Lean file](../../lib/TopComb/AlmostCovers/Fractional.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.harmonic_limit` | [Lean file](../../lib/TopComb/AlmostCovers/Rounding.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.subset_sum` | [Lean file](../../lib/TopComb/AlmostCovers/SubsetSums.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.layer_sum` | [Lean file](../../lib/TopComb/AlmostCovers/SubsetSums.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.binary_equality` | [Lean file](../../lib/TopComb/AlmostCovers/Weights.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.minimum_four` | [Lean file](../../lib/TopComb/AlmostCovers/Small.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.lower_three` | [Lean file](../../lib/TopComb/AlmostCovers/Lower.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.lower_four` | [Lean file](../../lib/TopComb/AlmostCovers/Lower.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.isolated_degree` | [Lean file](../../lib/TopComb/AlmostCovers/Products.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.integral_exact` | [Lean file](../../lib/TopComb/AlmostCovers/Rounding.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.Fractional.lower` | [Lean file](../../lib/TopComb/AlmostCovers/Fractional.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.integral_lower` | [Lean file](../../lib/TopComb/AlmostCovers/Fractional.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.integral_upper` | [Lean file](../../lib/TopComb/AlmostCovers/Rounding.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.two_cube` | [Lean file](../../lib/TopComb/AlmostCovers/Small.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.three_cube` | [Lean file](../../lib/TopComb/AlmostCovers/Small.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.minimum_one` | [Lean file](../../lib/TopComb/AlmostCovers/Small.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |
| `TopComb.AlmostCovers.minimum_two` | [Lean file](../../lib/TopComb/AlmostCovers/Small.lean) | [Audit](../../lib/Audit/AlmostCovers.lean) |

## Differences from the paper

A hyperplane that does not contain the origin is given by the vector a ≠ 0 in its equation ⟨a, x⟩ =
1.

The lower bounds for k = 3 and k = 4 are proved without the punctured Nullstellensatz of Ball and
Serra. An alternating sum over all but two or three coordinates reduces them to an identity for
polynomials in two or three variables, which the kernel of Lean checks on monomials.

A fractional cover may use any family of hyperplanes, also an infinite one, and its total weight may
be infinite.

The upper bound for fractional covers is proved by induction on the dimension. The paper counts the
hyperplanes through a vertex with a binomial identity.

The permutations in the proof of Theorem 1.3 have no shorter initial part with sum 1. In the paper
all shorter initial parts have a sum less than 1.

The asymptotic value in Theorem 1.2 follows from the bound with the additional term 2ⁿ. The paper
uses Lemma 3.1 and the monotonicity in k.


## Not formalized

- Lemma 2.1, the punctured Nullstellensatz of Ball and Serra, which the paper cites.
- The computer results for n = 4 and n = 5 after Theorem 3.4.
- The remarks of Section 4: the proof of Conjecture 4.2 by Alon, the lower bound (1 − o(1))k ln k,
  and the statements on the number of vertices that are covered less than k times.

## Sources consulted

- arXiv:1904.12885v2 (full text)
