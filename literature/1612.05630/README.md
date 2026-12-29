# Tverberg plus minus

Imre Bárány, Pablo Soberón, *Tverberg plus minus*, Discrete & Computational Geometry 60 (2018),
588–598 (2016).

Source: arXiv:1612.05630 — https://arxiv.org/abs/1612.05630

Formalized in this collection; the authors of the paper were not involved.

In general position (r - 1)(d + 1) + 1 points of dimension d can be partitioned into r sets with at
most d + 1 points each whose affine hulls meet in one point, such that in the affine combinations
that represent this point exactly k coefficients are negative, for every k ≤ r - 1. The set of the
points with a negative coefficient can be prescribed if it has at most r - 1 points and can be
separated from the other points by a hyperplane. Theorems 1.2 and 1.3, Proposition 1.1, Theorem 3.1,
Corollary 3.1 and Theorem 4.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.PlusMinus.exists_partition_card_neg_eq` | proved | For k ≤ r - 1 there is a proper partition of (r - 1)(d + 1) + 1 algebraically independent points into r sets such that exactly k coefficients are negative. |
| Theorem 1.3 | `TopComb.PlusMinus.exists_partition_neg_iff_mem` | proved | If M has at most r - 1 points and the convex hulls of M and of the other points are disjoint, then there is a proper partition for which exactly the points of M have a negative coefficient. |
| Proposition 1.1, uniqueness of the coefficients | `TopComb.PlusMinus.existsUnique_isCommonAffineCombination` | proved | A proper partition of (r - 1)(d + 1) + 1 algebraically independent points has exactly one common affine combination. |
| Proposition 1.1, first part | `TopComb.PlusMinus.exists_iInter_affineSpan_eq_singleton` | proved | The affine hulls of the sets of a proper partition of (r - 1)(d + 1) + 1 algebraically independent points have exactly one common point. |
| Proposition 1.1, second part | `TopComb.PlusMinus.iInter_affineSpan_eq_empty` | proved | For at most (r - 1)(d + 1) algebraically independent points the affine hulls of the sets of a partition into r sets have no common point. |
| Theorem 3.1 | `TopComb.PlusMinus.exists_partition_neg_iff_mem_or` | proved | If the convex hulls of M and of the other points are disjoint, then there is a proper partition for which either exactly the points of M or exactly the other points have a negative coefficient. |
| Corollary 3.1 | `TopComb.PlusMinus.exists_partition_card_neg_eq_half` | proved | For even r and d there is a proper partition for which exactly half of the coefficients are negative. |
| Theorem 4.1 | `TopComb.exists_equal_coefficients_signs` | proved | For (r - 1)d + 1 color classes of r points there is a colorful partition into r sets with the same coefficients for all sets, such that the coefficients are positive for exactly the colors in M or for exactly the other colors. |
| Introduction, bound for k | `TopComb.PlusMinus.IsCommonAffineCombination.card_neg_add_le` | proved | At most n - r of the n coefficients are negative. |
| Section 3, arbitrary points | `TopComb.PlusMinus.exists_signed_partition` | proved | The version of the main construction for points in arbitrary position, with weak inequalities for the coefficients. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PlusMinus.exists_partition_card_neg_eq` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/AlgebraicallyIndependent.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.PlusMinus.exists_partition_neg_iff_mem` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/AlgebraicallyIndependent.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.PlusMinus.existsUnique_isCommonAffineCombination` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/AlgebraicallyIndependent.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.PlusMinus.exists_iInter_affineSpan_eq_singleton` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/AlgebraicallyIndependent.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.PlusMinus.iInter_affineSpan_eq_empty` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/AlgebraicallyIndependent.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.PlusMinus.exists_partition_neg_iff_mem_or` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/AlgebraicallyIndependent.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.PlusMinus.exists_partition_card_neg_eq_half` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/AlgebraicallyIndependent.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.exists_equal_coefficients_signs` | [Lean file](../../lib/TopComb/ColoredTverberg/EqualCoefficientsSigns.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.PlusMinus.IsCommonAffineCombination.card_neg_add_le` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/AlgebraicallyIndependent.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |
| `TopComb.PlusMinus.exists_signed_partition` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Sarkaria.lean) | [Audit](../../lib/Audit/TverbergPlusMinusSigns.lean) |

## Differences from the paper

General position means, as in the paper, that all coordinates are algebraically independent over the
rational numbers.

The partition in Theorems 1.3 and 3.1 is proper, that is, its sets have at least 1 and at most d + 1
points. This property and the fact that no coefficient vanishes are part of the statements.

A dependence with few points is chosen in the application of the colorful Carathéodory theorem. The
successive exchange of points in Section 6 of the paper is not used.

The polynomials in the proof of Proposition 1.1 are Gram determinants.


## Not formalized

- The two examples of Section 2, which concern the conditions on M, are not formalized.
- The remarks without proof on the case r = 2 and on the search by computer are not formalized.

## Sources consulted

- arXiv:1612.05630v4 (full text)
