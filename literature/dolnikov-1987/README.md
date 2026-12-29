# Jung constant in l₁ⁿ

Vladimir L. Dol'nikov, *Jung constant in l₁ⁿ*, Mathematical Notes 42 (4), 787–791; Russian original:
Matematicheskie Zametki 42 (4), 519–526 (1987).

Source: doi:10.1007/BF01138311 — https://doi.org/10.1007/BF01138311

Formalized in this collection; the authors of the paper were not involved.

The Jung constant of ℓ₁ⁿ is n/(n+1) exactly if there is a Hadamard matrix of order n+1; it is at
most (n−1)/n for even n, with equality if there is a Hadamard matrix of order n. The theorem, the
general bound n/(n+1) of Lemma 1, the bound in even dimension, and the values from Hadamard
matrices.

Formalization: TopComb; paper package 2607.18447.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem | `NormedGH.jungConst_l1_eq_iff` | proved | J(ℓ₁ⁿ) = n/(n+1) if and only if there is a Hadamard matrix of order n+1. |
| Theorem, form with balls | `TopComb.exists_isHadamard_iff_forall_le` | proved | The constant n/(n+1) is best possible in ℓ₁ⁿ if and only if there is a Hadamard matrix of order n+1. |
| Theorem, points from a Hadamard matrix | `TopComb.exists_points_of_isHadamard` | proved | A Hadamard matrix of order n+1 gives n+1 points with distances one that lie in no ball of radius less than n/(n+1). |
| Lemma 1, the bound (Bohnenblust) | `NormedGH.jungConst_le_finrank_div` | proved-weaker | The Jung constant of an n-dimensional normed space is at most n/(n+1). The lemma in the paper also describes the case of equality. |
| Lemma 1, the bound, form with balls | `TopComb.exists_forall_dist_le_div_mul` | proved-weaker | In an n-dimensional normed space a set with pairwise distances at most D lies in a ball of radius n/(n+1) · D. |
| Bound in even dimension (p. 523) | `NormedGH.jungConst_l1_le_of_even` | proved | J(ℓ₁ⁿ) ≤ (n−1)/n for even n ≥ 2. |
| Bound in even dimension, form with balls | `TopComb.exists_forall_dist_le_of_card_eq_two_mul` | proved | In dimension 2m a set with pairwise distances at most D lies in a ball of radius (2m−1)/(2m) · D. |
| Remark 1, values | `NormedGH.jungConst_l1_of_isHadamard` | proved | A Hadamard matrix of order h gives J(ℓ₁ⁿ) = (h−1)/h for n = h−1 and n = h. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NormedGH.jungConst_l1_eq_iff` | [Lean file](../../papers/2607.18447/NormedGH/JungValues.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `TopComb.exists_isHadamard_iff_forall_le` | [Lean file](../../lib/TopComb/Convex/EnclosingBallL1.lean) | [Audit](../../lib/Audit/EnclosingBallL1.lean) |
| `TopComb.exists_points_of_isHadamard` | [Lean file](../../lib/TopComb/Convex/EnclosingBallL1.lean) | [Audit](../../lib/Audit/EnclosingBallL1.lean) |
| `NormedGH.jungConst_le_finrank_div` | [Lean file](../../papers/2607.18447/NormedGH/JungValues.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `TopComb.exists_forall_dist_le_div_mul` | [Lean file](../../lib/TopComb/Convex/BallIntersection.lean) | [Audit](../../lib/Audit/BallIntersection.lean) |
| `NormedGH.jungConst_l1_le_of_even` | [Lean file](../../papers/2607.18447/NormedGH/JungValues.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `TopComb.exists_forall_dist_le_of_card_eq_two_mul` | [Lean file](../../lib/TopComb/Convex/EnclosingBallL1.lean) | [Audit](../../lib/Audit/EnclosingBallL1.lean) |
| `NormedGH.jungConst_l1_of_isHadamard` | [Lean file](../../papers/2607.18447/NormedGH/JungValues.lean) | [Audit](../../papers/2607.18447/Audit.lean) |

## Differences from the paper

The paper defines the Jung constant as the largest radius of a set of diameter at most 1; Lean takes
the supremum of radius over diameter for bounded sets with more than one point. The two agree by
scaling.

The Theorem is not numbered in the paper.


## Not formalized

- The description of equality in Lemma 1 by extreme points of the unit ball and of its dual.
- Remark 2 on regular simplices inscribed in a cube, and the comparison with a condition of
  Leichtweiß at the end of the paper.

## Sources consulted

- Matematicheskie Zametki 42 (4) (1987), 519–526 (Russian original, complete)
- https://www.mathnet.ru/eng/mzm5015 (bibliographic data)
