# A fractional Helly theorem for boxes

Imre Bárány, Ferenc Fodor, Álvaro Martínez-Pérez, Luis Montejano, Déborah Oliveros, Attila Pór, *A
fractional Helly theorem for boxes*, Computational Geometry: Theory and Applications 48 (2015), no.
3, 221-224 (2014).

Source: arXiv:1410.0467 — https://arxiv.org/abs/1410.0467

Formalized in this collection; the authors of the paper were not involved.

If more than a fraction 1 - 1/d of the pairs of finitely many axis-parallel boxes in ℝ^d intersect,
then a positive fraction of the boxes has a common point, and the threshold 1 - 1/d is best
possible. The paper derives this from a Turán type bound for the number of intersecting pairs.
Theorems 1 and 2, Proposition 1, Corollary 1, Example 1 and the fractional Helly theorem of the
abstract.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, open boxes | `TopComb.Piercing.maxIntersectingPairs_isOpenBox_lt` | proved | For n ≥ k ≥ d ≥ 1 the largest number T(n, k, d) of intersecting pairs in a family of n open boxes in ℝ^d without k + 1 boxes with a common point is less than (d - 1)/(2d) n² + (2k + d)/(2d) n. |
| Theorem 1, closed boxes | `TopComb.Piercing.maxIntersectingPairs_isClosedBox_lt` | proved | The same bound for closed boxes. |
| Theorem 1, smaller linear term | `TopComb.Piercing.maxIntersectingPairs_le_of_isIntervalProduct` | proved | For k, d ≥ 1 and every n the number of intersecting pairs is at most (d - 1)/(2d) n² + (2k + d - 3)/(2d) n, for arbitrary products of intervals. |
| Proposition 1, open intervals | `TopComb.Piercing.maxIntersectingPairs_isOpenBox_one` | proved | T(n, k, 1) = (k - 1) n - C(k, 2) for 1 ≤ k ≤ n. |
| Proposition 1, closed intervals | `TopComb.Piercing.maxIntersectingPairs_isClosedBox_one` | proved | The same value for closed intervals. |
| Corollary 1 | `TopComb.Piercing.exists_le_ncard_of_box` | proved | For ε > 0 and n ≥ 1, if at least ((d - 1)/(2d) + ε) n² pairs of n boxes intersect, some point lies in at least d n ε - d/2 + 1 of the boxes. |
| Fractional Helly theorem for boxes (abstract) | `TopComb.Piercing.exists_pos_forall_box` | proved | For 1 - 1/d < α ≤ 1 there is β > 0 such that in every family of n boxes in ℝ^d with at least α C(n, 2) intersecting pairs some point lies in at least β n of the boxes. |
| Fractional Helly theorem for boxes, explicit constant | `TopComb.Piercing.exists_mul_le_ncard_of_box` | proved | One can take β = (α - (1 - 1/d))/2. |
| Theorem 2 | `TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard_of_box` | proved | If at least α C(n, 2) pairs of n boxes intersect and α ≤ 1, some point lies in at least (1 - d √(1 - α)) n of the boxes. |
| Example 1, open boxes | `TopComb.Piercing.exists_isOpenBox_intersectionGraph_eq_turanGraph` | proved | For d ≥ 1 there are n different open boxes in ℝ^d whose intersection graph is the Turán graph T(n, d) such that no point lies in more than d of them. |
| Example 1, closed boxes | `TopComb.Piercing.exists_isClosedBox_intersectionGraph_eq_turanGraph` | proved | The same for closed boxes. |
| The threshold (abstract), open boxes | `TopComb.Piercing.exists_isOpenBox_forall_ncard_le` | proved | For α ≤ 1 - 1/d and every n there are n different open boxes in ℝ^d with at least α C(n, 2) intersecting pairs such that no point lies in more than d of them. |
| The threshold (abstract), closed boxes | `TopComb.Piercing.exists_isClosedBox_forall_ncard_le` | proved | The same for closed boxes. |
| Main theorem and Example 1 combined | `TopComb.Piercing.exists_hasFractionalHelly_isOpenBox_iff` | proved | For open boxes in ℝ^d some β > 0 belongs to α if and only if α > 1 - 1/d. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Piercing.maxIntersectingPairs_isOpenBox_lt` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.maxIntersectingPairs_isClosedBox_lt` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.maxIntersectingPairs_le_of_isIntervalProduct` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.maxIntersectingPairs_isOpenBox_one` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.maxIntersectingPairs_isClosedBox_one` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_le_ncard_of_box` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_pos_forall_box` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_mul_le_ncard_of_box` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard_of_box` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_isOpenBox_intersectionGraph_eq_turanGraph` | [Lean file](../../lib/TopComb/Piercing/BoxPairExamples.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_isClosedBox_intersectionGraph_eq_turanGraph` | [Lean file](../../lib/TopComb/Piercing/BoxPairExamples.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_isOpenBox_forall_ncard_le` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_isClosedBox_forall_ncard_le` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |
| `TopComb.Piercing.exists_hasFractionalHelly_isOpenBox_iff` | [Lean file](../../lib/TopComb/Piercing/BoxFractionalHelly.lean) | [Audit](../../lib/Audit/BoxFractionalHelly.lean) |

## Differences from the paper

Families are indexed, so boxes may be repeated. The families of the examples have different members.

A family may contain open and closed boxes at the same time in Corollary 1, Theorem 2 and the
fractional Helly theorem. Closed boxes may be degenerate.

Corollary 1 assumes n ≥ 1, and d ≥ 1 is assumed except in Theorem 2, as the paper implicitly does.
The size of the subfamily in Corollary 1 is read as a lower bound, also if the printed number is not
an integer.

Theorem 2 has no lower bound for α; for α ≤ 1 - 1/d² its bound is not positive.

Theorem 1 is proved with a smaller linear term, without the reduction to boxes with different end
points.

Theorem 2 uses Proposition 1 in place of a cited sharp fractional Helly theorem for intervals.


## Not formalized

- The theorems of Helly, Katchalski–Liu and Kalai quoted in the introduction, which the proofs do
  not use.

## Sources consulted

- arXiv:1410.0467v1 (full text)
