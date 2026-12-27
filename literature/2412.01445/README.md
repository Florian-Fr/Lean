# The fractional Helly number for separable convexity spaces

Andreas F. Holmsen, Zuzana Patáková, *The fractional Helly number for separable convexity spaces*,
preprint (2024).

Source: arXiv:2412.01445 — https://arxiv.org/abs/2412.01445

Formalized in this collection; the authors of the paper were not involved.

A theorem of Bárány and Matoušek on convex lattice sets is extended to convexity spaces in which
halfspaces separate points from convex sets. If the Radon number is finite and the halfspaces have
dual VC dimension d, the fractional Helly number is at most d + 1. All numbered statements and the
examples of Section 1.3 on boxes and on polynomial inequalities.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.AbstractConvexity.fractionalHellyNumber_le_of_isSeparable` | proved | If the Radon number of a separable convexity space is finite and the halfspaces have dual VC dimension at most d, the fractional Helly number is at most d + 1. |
| Theorem 1, uniform form | `TopComb.AbstractConvexity.exists_hasFractionalHelly_of_isSeparable` | proved | The function β in the fractional Helly property depends only on d and the bound r for the Radon number. |
| Corollary 2 | `TopComb.AbstractConvexity.fractionalHellyNumber_le_two_pow` | proved | The fractional Helly number of a separable convexity space with Radon number at most r is at most 2^r. |
| Proposition 3 | `TopComb.AbstractConvexity.exists_polynomialConvexity_same_intersections` | proved | Every family of subsets of a finite set has the same intersection pattern as a family of solution sets of finite systems of quadratic inequalities on the line. |
| Proposition 4 | `TopComb.AbstractConvexity.exists_hasWeakColorfulHelly_of_isSeparable` | proved | If d + 1 families of p convex sets satisfy the colorful Helly hypothesis, one of the families has m members with a common point, where p depends on r, d and m. |
| Lemma 5 | `TopComb.AbstractConvexity.exists_separated_of_iInter_hull_eq_empty` | proved | If the hulls of several families of points have no common point, a halfspace contains one of the families and misses a fixed fraction of another one. |
| Lemma 6 | `TopComb.AbstractConvexity.exists_inter_nonempty_or_isSeparablePart` | proved | A function on the edges of a large complete multipartite hypergraph has hulls with a common point, or a smaller complete multipartite hypergraph has a separable part. |
| Section 1.3, box convexity | `TopComb.AbstractConvexity.fractionalHellyNumber_boxConvexity` | proved | The fractional Helly number of the axis-parallel boxes in ℝ^d is d + 1. |
| Section 1.3, polynomial inequalities | `TopComb.AbstractConvexity.fractionalHellyNumber_polynomialSolutionSets` | proved | For degree at least 2 the solution sets of finite systems of polynomial inequalities on ℝ^d have no fractional Helly number. |
| Section 1.3, the closure system | `TopComb.AbstractConvexity.fractionalHellyNumber_polynomialConvexity` | proved | The same for systems that may be infinite. This family is closed under intersections. |
| Section 1.3, halfspaces for polynomial inequalities | `TopComb.AbstractConvexity.not_dualVCDimLE_halfspaces_polynomialConvexity` | proved | For degree at least 2 the family of all halfspaces has infinite dual VC dimension. |
| Section 2, a theorem of Erdős and Simonovits | `TopComb.exists_card_injective_boxArrays_ge` | proved | A dense set of k-tuples contains a positive fraction of all boxes with sides of s elements. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AbstractConvexity.fractionalHellyNumber_le_of_isSeparable` | [Lean file](../../lib/TopComb/AbstractConvexity/SeparableFractionalHelly.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.exists_hasFractionalHelly_of_isSeparable` | [Lean file](../../lib/TopComb/AbstractConvexity/SeparableFractionalHelly.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.fractionalHellyNumber_le_two_pow` | [Lean file](../../lib/TopComb/AbstractConvexity/SeparableFractionalHelly.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.exists_polynomialConvexity_same_intersections` | [Lean file](../../lib/TopComb/AbstractConvexity/PolynomialConvexity.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.exists_hasWeakColorfulHelly_of_isSeparable` | [Lean file](../../lib/TopComb/AbstractConvexity/WeakColorfulHelly.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.exists_separated_of_iInter_hull_eq_empty` | [Lean file](../../lib/TopComb/AbstractConvexity/WeakColorfulHelly.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.exists_inter_nonempty_or_isSeparablePart` | [Lean file](../../lib/TopComb/AbstractConvexity/WeakColorfulHelly.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.fractionalHellyNumber_boxConvexity` | [Lean file](../../lib/TopComb/AbstractConvexity/BoxConvexity.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.fractionalHellyNumber_polynomialSolutionSets` | [Lean file](../../lib/TopComb/AbstractConvexity/PolynomialConvexity.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.fractionalHellyNumber_polynomialConvexity` | [Lean file](../../lib/TopComb/AbstractConvexity/PolynomialConvexity.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.AbstractConvexity.not_dualVCDimLE_halfspaces_polynomialConvexity` | [Lean file](../../lib/TopComb/AbstractConvexity/PolynomialConvexity.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |
| `TopComb.exists_card_injective_boxArrays_ge` | [Lean file](../../lib/TopComb/Combinatorics/DenseBoxes.lean) | [Audit](../../lib/Audit/SeparableConvexity.lean) |

## Differences from the paper

Theorem 1 is proved for every separating family of convex sets in place of the family of all
halfspaces, and closure under nested unions is not assumed.

In the space of quadratic inequalities on the line every finite set is a halfspace, so the family of
all halfspaces has infinite dual VC dimension. The solution sets of one inequality form a separating
family of finite dual VC dimension.

Proposition 3 is proved in every dimension d ≥ 1 and for every degree k ≥ 2.

The supersaturation theorem, which the paper quotes, is proved.


## Not formalized

- The Radon number of box convexity and the values for convex lattice sets, which are quoted.
- The theorem of Matoušek on set systems of bounded dual VC dimension, which is quoted for
  comparison.

## Sources consulted

- arXiv:2412.01445v4 (full text)
