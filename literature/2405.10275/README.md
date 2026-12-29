# The Helly number of Hamming balls and related problems

Noga Alon, Zhihan Jin, Benny Sudakov, *The Helly number of Hamming balls and related problems*,
arXiv preprint (2024).

Source: arXiv:2405.10275 — https://arxiv.org/abs/2405.10275

Formalized in this collection; the authors of the paper were not involved.

Let n > t. If every at most 2^(t+1) members of a family of Hamming balls of radius t in X^n have a
common point, then all of them have a common point, and 2^(t+1) is the smallest number with this
property. The proof bounds the number of pairs of points a_i, b_i such that a_i and b_i are at
distance greater than t and a_i and b_j with i ≠ j are at distance at most t. The theorems on the
Helly number, the Radon number and the pairs of points in Sections 1 to 3, and the theorems of
Section 4 on fractional Helly theorems, (p, q)-theorems and sequences of sets.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.HammingBalls.hellyNumber_hammingBalls` | proved | For n > t and every set X with at least two elements the Helly number of the Hamming balls of radius t in X^n is 2^(t+1). |
| Theorem 1.2 | `TopComb.HammingBalls.exists_card_le_iInter_eq` | proved | Every finite family of Hamming balls of radius t in X^n contains at most 2^(t+1) balls with the same intersection as the whole family. |
| Section 1.1, Helly number | `TopComb.HammingBalls.hellyNumber_hammingConvexity` | proved | The convexity space of the intersections of Hamming balls of radius t in X^n has the Helly number 2^(t+1). |
| Section 1.1, Radon number | `TopComb.HammingBalls.radonNumber_hammingConvexity` | proved | The convexity space of the intersections of Hamming balls of radius t in X^n has the Radon number 2^(t+1) + 1. |
| Proposition 1.4 | `TopComb.HammingBalls.le_choose_of_mem_pairSizes` | proved | The number f(t; X) is at most the binomial coefficient C(2t + 2, t + 1). |
| Theorem 1.5 | `TopComb.HammingBalls.isGreatest_pairSizes` | proved | The number 2^(t+1) is the largest m for which there are n > t and m pairs a_i, b_i in X^n such that a_i and b_i are at distance greater than t and a_i and b_j with i ≠ j are at distance at most t. |
| Theorem 1.6 | `TopComb.HammingBalls.isGreatest_symmetricPairSizes` | proved | For binary strings 2^(t+1) is also the largest m if for i ≠ j only the sum of the distances of a_i, b_j and of a_j, b_i is assumed to be at most 2t. |
| Claim 2.2, inequality | `TopComb.HammingBalls.two_mul_diametricVolume_le` | proved | The numbers V(n, d) satisfy V(n, d) ≥ 2V(n - 1, d - 1). |
| Claim 2.2, equality | `TopComb.HammingBalls.diametricVolume_succ_even` | proved | For even d the numbers V(n, d) and 2V(n - 1, d - 1) are equal. |
| Theorem 2.3 | `TopComb.HammingBalls.sum_diametricVolume_div_le_one` | proved | If a_i and b_i are at distance t + s_i with s_i ≥ 1, and a_i and b_j with i ≠ j are at distance at most t, then the sum of the numbers V(t + s_i, s_i)/2^(t + s_i) is at most 1. |
| Theorem 2.3, second part | `TopComb.HammingBalls.mul_diametricVolume_le_of_mem_pairSizes` | proved | If all s_i are at least s, then the number of pairs is at most 2^(t+s)/V(t + s, s). |
| Theorem 3.1 | `TopComb.HammingBalls.sum_diametricVolume_div_le_one_bool` | proved | For binary strings the inequality of Theorem 2.3 holds if for i ≠ j the sum of the distances of a_i, b_j and of a_j, b_i is at most 2t. |
| Theorem 3.1, second part | `TopComb.HammingBalls.mul_diametricVolume_le_of_mem_symmetricPairSizes` | proved | If all s_i are at least s, then the number of pairs of binary strings in Theorem 3.1 is at most 2^(t+s)/V(t + s, s). |
| Section 3, codes | `TopComb.HammingBalls.card_mem_pairSizes_of_code` | proved | A binary code of length t + s and minimum distance at least s with m words gives m pairs of points with the properties required for f(t, s; {0, 1}). |
| Theorem 3.3 | `TopComb.HammingBalls.exists_isGreatest_symmetricPairSizes` | proved | For every set X with three or four elements the largest number of pairs in the sense of Theorem 1.6 is between 3^t and 3^(t+1). |
| Theorem 3.4 | `TopComb.HammingBalls.card_mul_sum_choose_le` | proved | Let s > 2l and k ≥ l. If \|A_i\| + \|B_i\| = s and \|A_i ∩ B_i\| ≤ l for all i, and \|A_i ∩ B_j\| + \|A_j ∩ B_i\| ≥ 2(k + 1) for i ≠ j, then the number of pairs is at most 2^(s - 2l - 1) divided by the sum of the binomial coefficients C(s - 2l - 1, i) with i ≤ k - l. |
| Theorem 4.1 (1) | `TopComb.HammingBalls.exists_sq_mul_le_card_ball` | proved | If X is finite and an α-fraction of the pairs among finitely many Hamming balls of radius t in X^n intersect, then some point is in at least an α²/(2C(4t, t)\|X\|^t)-fraction of the balls. |
| Theorem 4.1 (2) | `TopComb.HammingBalls.exists_mul_le_card_ball` | proved | If an α-fraction of the (t + 2)-tuples among finitely many Hamming balls of radius t in X^n have a common point, then some point is in at least an α/(e(t + 1))^(t+1)-fraction of the balls. |
| Theorem 4.2, finite X | `TopComb.HammingBalls.exists_piercing_of_finite` | proved | Let X be finite and 2 ≤ q ≤ t + 1. If among any p of finitely many Hamming balls of radius t some q have a common point, then at most p^q q^t \|X\|^(t+2-q) 2^(7t) points meet all balls. |
| Theorem 4.2, q = t + 2 | `TopComb.HammingBalls.exists_piercing` | proved | If among any p Hamming balls of a family some t + 2 have a common point, then at most 3e^(2t) p^(t+1) points meet all balls. |
| Section 4, the number t + 2 | `TopComb.HammingBalls.exists_forall_card_ball_le` | proved | For infinite X and every m there are m Hamming balls of radius t in X^(t+1) such that any t + 1 of them have a common point and no point is in more than t + 1 of them. |
| Lemma 4.3 | `TopComb.HammingBalls.exists_covering_by_distance` | proved | For d ≤ t and points a, b there are C(4t - d, t - d)\|X\|^(t-d) points that meet all Hamming balls of radius t with a center p at distance at most min(dist(a, b), 2t - d) from a and at most 2t from b. |
| Proposition 4.8 | `TopComb.HammingBalls.exists_isGreatest_setPairSizes` | proved | For \|X\| ≥ a + b the largest number f(n, t, a, b; X) of pairs of sequences of n sets is between C(n, t + 1)(C(a + b, b) - 2)^(t+1) and C(n, t + 1)C(a + b, b)^(t+1). |
| Section 4, the case n = t + 1 | `TopComb.HammingBalls.isGreatest_setPairSizes_succ` | proved | For \|X\| ≥ a + b the number f(t + 1, t, a, b; X) is C(a + b, b)^(t+1), a theorem of Alon. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HammingBalls.hellyNumber_hammingBalls` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_card_le_iInter_eq` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.hellyNumber_hammingConvexity` | [Lean file](../../lib/TopComb/HammingBalls/RadonNumber.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.radonNumber_hammingConvexity` | [Lean file](../../lib/TopComb/HammingBalls/RadonNumber.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.le_choose_of_mem_pairSizes` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.isGreatest_pairSizes` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.isGreatest_symmetricPairSizes` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.two_mul_diametricVolume_le` | [Lean file](../../lib/TopComb/HammingBalls/DiametricVolume.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.diametricVolume_succ_even` | [Lean file](../../lib/TopComb/HammingBalls/DiametricVolume.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.sum_diametricVolume_div_le_one` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.mul_diametricVolume_le_of_mem_pairSizes` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.sum_diametricVolume_div_le_one_bool` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.mul_diametricVolume_le_of_mem_symmetricPairSizes` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.card_mem_pairSizes_of_code` | [Lean file](../../lib/TopComb/HammingBalls/PointPairs.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_isGreatest_symmetricPairSizes` | [Lean file](../../lib/TopComb/HammingBalls/PairVariants.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.card_mul_sum_choose_le` | [Lean file](../../lib/TopComb/HammingBalls/PairVariants.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_sq_mul_le_card_ball` | [Lean file](../../lib/TopComb/HammingBalls/Piercing.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_mul_le_card_ball` | [Lean file](../../lib/TopComb/HammingBalls/Piercing.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_piercing_of_finite` | [Lean file](../../lib/TopComb/HammingBalls/Piercing.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_piercing` | [Lean file](../../lib/TopComb/HammingBalls/Piercing.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_forall_card_ball_le` | [Lean file](../../lib/TopComb/HammingBalls/Piercing.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_covering_by_distance` | [Lean file](../../lib/TopComb/HammingBalls/Piercing.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.exists_isGreatest_setPairSizes` | [Lean file](../../lib/TopComb/HammingBalls/SequencesOfSets.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |
| `TopComb.HammingBalls.isGreatest_setPairSizes_succ` | [Lean file](../../lib/TopComb/HammingBalls/SequencesOfSets.lean) | [Audit](../../lib/Audit/HammingBallPairs.lean) |

## Differences from the paper

The numbers f(t, s; X) and f′(t, s; X) are the maxima of the sets pairSizes X t s and
symmetricPairSizes X t s. The upper bounds are proved for every member of these sets.

Theorem 3.4 has the condition s > 2l in the formal statement. For at least two pairs it follows from
the other conditions. For a single pair with s ≤ 2l the expression in the bound has a negative
exponent.

The paper describes the convexity space of the Hamming balls for finite X. The formal definition
contains the empty set by definition, and the statements hold for all X with at least two elements.

The binomial bound in Proposition 1.4 is derived from the bound 2^(t+1). The paper derives it from a
theorem of Füredi.

The formal versions of Theorems 4.1 and 4.2 have explicit constants in place of the symbols O and Ω.
Theorem 4.1 is stated for 0 ≤ α ≤ 1, without the condition α > 12/m. The upper bound α ≤ 1 follows
from the condition on the tuples if there are at least as many balls as a tuple has entries.

The proof of the case n = t + 1 of Proposition 4.8 uses polynomials. The paper cites this theorem of
Alon.


## Not formalized

- The remarks on a threshold version of the Prague dimension of graphs in Section 4.
- The values of f(t, s; X) for perfect codes and the lower bounds from BCH codes.

## Sources consulted

- arXiv:2405.10275v2 (full text)
