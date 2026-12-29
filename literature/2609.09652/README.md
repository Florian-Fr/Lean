# Gromov–Hausdorff Distance Between Euclidean Unit Balls

Henry Adams, Kushagri Sharma, *Gromov–Hausdorff Distance Between Euclidean Unit Balls*, preprint
(2026).

Source: arXiv:2609.09652 — https://arxiv.org/abs/2609.09652

Formalized in this collection; the authors of the paper were not involved.

The paper studies the Gromov–Hausdorff distance between unit balls of Euclidean spaces of different
dimensions m > n ≥ 1. The distance is larger than 1/2 by an explicit amount that depends on n, and
it is less than 1. For fixed n it tends to 1 as m grows, and the distance between the unit ball of
the Hilbert space ℓ² and an n-dimensional ball is 1. Propositions 1 and 3, Theorems 2 and 4, Lemma
4.2, Proposition 4.5 and Theorem 5.1, with the limits from the abstract and the introduction.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 1 | `TopComb.BallDistance.eighth_le` | proved | The distance between unit balls of dimensions m > n is at least 1/8. |
| Theorem 2 | `TopComb.BallDistance.lower` | proved | The distance between unit balls of dimensions m > n is at least 1/(1 + αₙ). |
| Theorem 2, bound by one half | `TopComb.BallDistance.half_lt` | proved | The distance between unit balls of dimensions m > n is larger than 1/2. |
| Section 1, monotonicity of the bound | `TopComb.BallDistance.bound_strictAnti` | proved | The numbers 1/(1 + αₙ) are strictly decreasing in n. |
| Section 1, limit of the bound | `TopComb.BallDistance.bound_tendsto` | proved | The numbers 1/(1 + αₙ) tend to 1/2. |
| Definition 4.1 and Lemma 4.2, attained supremum | `TopComb.BallDistance.greatest_separation` | proved | The supremum αₙ is attained by two finite sets of diameter at most 1 whose convex hulls meet. |
| Lemma 4.2 | `TopComb.BallDistance.alpha_formula` | proved | The square of αₙ is n/(n + 2) for even n and (n² + 2n − 1)/((n + 1)(n + 3)) for odd n. |
| Proposition 3 | `TopComb.BallDistance.covering_bound` | proved | The distance between unit balls of dimensions m ≥ 1 and n is at least 1 minus the least radius with which m balls with centers in the n-dimensional ball cover it. |
| Section 1, covering radii | `TopComb.BallDistance.cover_tendsto_zero` | proved | For fixed n the covering radius of the n-dimensional ball by m points tends to 0 as m grows. |
| Abstract, limit of the distance | `TopComb.BallDistance.tendsto_one` | proved | For fixed n the distance between the unit balls of dimensions m and n tends to 1 as m grows. |
| Proposition 4.5 | `TopComb.BallDistance.infinite_eq_one` | proved | The distance between the unit ball of ℓ² and the n-dimensional unit ball is 1, for every n ≥ 0. |
| Theorem 5.1 | `TopComb.BallDistance.odd_surjection` | proved | For m > n ≥ 1 there is a continuous odd surjection from the n-dimensional to the m-dimensional unit ball that is a linear isometry on the boundary sphere. |
| Theorem 4 | `TopComb.BallDistance.upper` | proved | For m > n ≥ 1 the distance between the unit balls of dimensions m and n is less than 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BallDistance.eighth_le` | [Lean file](../../lib/TopComb/BallDistance/Chord.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.lower` | [Lean file](../../lib/TopComb/BallDistance/Chord.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.half_lt` | [Lean file](../../lib/TopComb/BallDistance/Chord.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.bound_strictAnti` | [Lean file](../../lib/TopComb/BallDistance/Asymptotic.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.bound_tendsto` | [Lean file](../../lib/TopComb/BallDistance/Asymptotic.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.greatest_separation` | [Lean file](../../lib/TopComb/BallDistance/Alpha.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.alpha_formula` | [Lean file](../../lib/TopComb/BallDistance/Alpha.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.covering_bound` | [Lean file](../../lib/TopComb/BallDistance/Cover.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.cover_tendsto_zero` | [Lean file](../../lib/TopComb/BallDistance/Limit.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.tendsto_one` | [Lean file](../../lib/TopComb/BallDistance/Limit.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.infinite_eq_one` | [Lean file](../../lib/TopComb/BallDistance/Infinite.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.odd_surjection` | [Lean file](../../lib/TopComb/BallDistance/Surjection.lean) | [Audit](../../lib/Audit/BallDistance.lean) |
| `TopComb.BallDistance.upper` | [Lean file](../../lib/TopComb/BallDistance/Upper.lean) | [Audit](../../lib/Audit/BallDistance.lean) |

## Differences from the paper

Proposition 1 is deduced from Theorem 2. The paper has a separate proof with ambient Čech complexes
and homology.

Theorem 2 is proved with a continuous selection from the convex hulls of the values on small balls.
The paper uses a piecewise linear map on an antipode-preserving triangulation.

The value of αₙ comes from a theorem of the library on two simplices that meet, which was formalized
after a paper of Dibble (arXiv:2504.02276). The variance computation is the same as in Appendix A. A
theorem of Kirchberger type bounds the number of points, in place of a vertex of the intersection.

Proposition 3 is proved directly with the closures of the preimages of the covering balls. The paper
goes through the distance to a finite metric space, Lemma 4.4.

The curve in Theorem 5.1 is constructed with a map from the Cantor set and the extension theorem of
Tietze. The paper starts from the curve of Peano and uses induction on the dimension.

For the ball of ℓ², which is not compact, the distance is defined by correspondences.


## Not formalized

- Lemma 4.4 on the distance between a ball and a finite metric space, as a separate statement.
- Remark 4.3 on the distance between a sphere and a ball, as a separate statement.
- The numerical comparison of the two lower bounds in Section 4.
- Appendix C on curvature sets.

## Sources consulted

- arXiv:2609.09652v2 (full text)
