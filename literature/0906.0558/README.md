# On Lines and Joints

Haim Kaplan, Micha Sharir, Eugenii Shustin, *On Lines and Joints*, arXiv (2009).

Source: arXiv:0906.0558 — https://arxiv.org/abs/0906.0558

Formalized in this collection; the authors of the paper were not involved.

A joint of a set of lines in d-dimensional space is a point on at least d of the lines, not all in a
common hyperplane. The largest number of joints of n lines is of order n^{d/(d-1)}. The upper bound
is proved with a polynomial of small degree that vanishes at the joints. Theorem 1, Proposition 2
and the Extensions (1) and (2).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.maxJoints_isTheta` | proved | The largest number of joints of a set of n lines in ℝ^d is Θ(n^{d/(d-1)}). |
| Theorem 1, upper bound | `TopComb.ncard_isJoint_le_rpow` | proved | For d ≥ 2, n lines in d-space over a field of characteristic zero have at most (2^d d!)^{1/(d-1)} n^{d/(d-1)} joints. |
| Theorem 1, upper bound with integer exponents | `TopComb.ncard_isJoint_pow_le` | proved | The number m of joints of n lines satisfies m^{d-1} ≤ 2^d d! n^d. |
| Theorem 1, the grid | `TopComb.exists_lines_pow_le_ncard_isJoint` | proved | For n ≥ d k^{d-1} there are n lines with at least k^d joints. |
| Definition of joints | `TopComb.isJoint_iff_iSup_direction_eq_top` | proved | A point is a joint if and only if the directions of the lines through it span the space. |
| Proposition 2 | `TopComb.PolynomialMethod.exists_vanishing_polynomial` | proved | For fewer than C(b + d, d) points in d-space there is a nonzero polynomial of degree at most b that vanishes at all of them. |
| Proof of Theorem 1, restriction to lines | `TopComb.PolynomialMethod.eval_line_eq_zero_of_card_lt` | proved | A polynomial of degree at most b that vanishes at more than b points of a line vanishes on the line. |
| Extension (1) | `TopComb.card_pow_le_of_isCurveJoint_self` | proved | The upper bound for curves with polynomial parametrizations, where n is the sum of the degrees. |
| Extension (2) | `TopComb.ncard_isJointOfRank_le_rpow` | proved | For s ≥ 2 the number of points in which the directions of the lines span a space of dimension at least s is at most (2^s s!)^{1/(s-1)} n^{s/(s-1)}. |
| Extensions (1) and (2) | `TopComb.card_pow_le_of_isCurveJoint` | proved | The bound of Extension (2) for curves with polynomial parametrizations. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.maxJoints_isTheta` | [Lean file](../../lib/TopComb/Incidences/Joints.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.ncard_isJoint_le_rpow` | [Lean file](../../lib/TopComb/Incidences/Joints.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.ncard_isJoint_pow_le` | [Lean file](../../lib/TopComb/Incidences/Joints.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.exists_lines_pow_le_ncard_isJoint` | [Lean file](../../lib/TopComb/Incidences/Joints.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.isJoint_iff_iSup_direction_eq_top` | [Lean file](../../lib/TopComb/Incidences/Joints.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.PolynomialMethod.exists_vanishing_polynomial` | [Lean file](../../lib/TopComb/PolynomialMethod/VanishingPolynomials.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.PolynomialMethod.eval_line_eq_zero_of_card_lt` | [Lean file](../../lib/TopComb/PolynomialMethod/VanishingPolynomials.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.card_pow_le_of_isCurveJoint_self` | [Lean file](../../lib/TopComb/Incidences/JointsOfCurves.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.ncard_isJointOfRank_le_rpow` | [Lean file](../../lib/TopComb/Incidences/Joints.lean) | [Audit](../../lib/Audit/Joints.lean) |
| `TopComb.card_pow_le_of_isCurveJoint` | [Lean file](../../lib/TopComb/Incidences/JointsOfCurves.lean) | [Audit](../../lib/Audit/Joints.lean) |

## Differences from the paper

The upper bound has the constant (2^d d!)^{1/(d-1)}; the paper takes a constant larger than (2^{d+1}
d!)^{1/(d-1)}.

The upper bound is proved over every field of characteristic zero, and all statements include d = 2.

A vanishing polynomial of least degree replaces the iteration over all higher derivatives.

In Extension (1) the curves have polynomial parametrizations.


## Not formalized

- Theorem 3 on the points of an algebraic curve in complex projective space with given embedding
  dimension, which is stated at the end of the paper as a further extension.
- Extension (1) for algebraic curves without a polynomial parametrization.
- The remarks on (k, s)-joints.

## Sources consulted

- arXiv:0906.0558v1 (full text)
