# Transversal numbers over subsets of linear spaces

Gennadiy Averkov, Robert Weismantel, *Transversal numbers over subsets of linear spaces*, arXiv
(2010).

Source: arXiv:1002.0948 — https://arxiv.org/abs/1002.0948

Formalized in this collection; the authors of the paper were not involved.

The Helly number of a set M in a real vector space is the least h such that every system of linear
inequalities without a solution in M has a subsystem of at most h inequalities without a solution in
M. For the points with n real and d integer coordinates it is (n + 1)2^d. If the Helly number of M
is finite, a fractional Helly theorem and a colored Helly theorem hold for M. The Radon numbers of
mixed integer spaces are estimated, and in the plane the Radon number is determined by the Helly
number except in one case. The survey of Amenta, De Loera and Soberón (arXiv:1508.07606) attributes
the mixed integer Helly theorem to A. J. Hoffman (1979), with a detailed proof by Averkov and
Weismantel. Theorems 1.1, 1.3, 1.4, 1.5 and 1.6, Proposition 1.2 and the consequences of Theorem 1.3
in Section 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, (1) | `TopComb.MixedHelly.helly_real_left` | proved | The Helly number of ℝⁿ × M is at most n + 1 times the Helly number of M. |
| Theorem 1.1, (2) | `TopComb.MixedHelly.helly_integer_right` | proved | The Helly number of M × ℤ^d is at least 2^d times the Helly number of M, for a nonempty set M. |
| Theorem 1.1, (3) | `TopComb.MixedHelly.helly_mixed` | proved | The Helly number of ℝⁿ × ℤ^d is (n + 1)2^d, for all n, d ≥ 0. |
| Section 1, theorem of Doignon, Bell and Scarf | `TopComb.MixedHelly.helly_lattice` | proved | The Helly number of ℤ^d is at most 2^d. |
| Proposition 1.2, (H) and (A) | `TopComb.MixedHelly.helly_iff_certificates` | proved | For a nonempty set M, the Helly number is at most h if and only if every finite system of linear inequalities without a solution in M has a subsystem of at most h inequalities without a solution in M. |
| Proposition 1.2, (H) and (B) | `TopComb.MixedHelly.helly_iff_opt` | proved | For a nonempty closed set M, the Helly number is at most h + 1 if and only if every finite supremum of an affine function over the solutions in M of a finite system is also the supremum for a subsystem of at most h inequalities. |
| Theorem 1.3 | `TopComb.MixedHelly.fractional` | proved | If the Helly number of a subset of a d-dimensional space is finite, then its fractional Helly number is at most d + 1. |
| Section 1, fractional Helly number of mixed integer spaces | `TopComb.MixedHelly.fractional_mixed` | proved | The fractional Helly number of ℝⁿ × ℤ^d is n + d + 1. |
| Section 1, (p, q)-theorem | `TopComb.MixedHelly.piercing` | proved | Let M be a subset of a d-dimensional space with finite Helly number and let p ≥ q ≥ d + 1. There is a number k such that every finite family of nonempty M-convex sets, among any p of which some q have a common point, is met by a set of at most k points. |
| Theorem 1.4 | `TopComb.MixedHelly.colored` | proved | If the Helly number of a subset of a d-dimensional space is finite, then for every r ≥ 2 there is a t with the following property. If d + 1 colors have t convex sets each and every choice of one set of each color has a common point, then some r sets of one color have a common point. |
| Theorem 1.5, (4) | `TopComb.MixedHelly.radon_integer_right` | proved | The Radon number of M × ℤ^d is at least (r − 1)2^d + 1, where r is the Radon number of M. |
| Theorem 1.5, (5) | `TopComb.MixedHelly.radon_mixed` | proved | The Radon number of ℝⁿ × ℤ^d is at least (n + 1)2^d + 1 and at most (n + d)(n + 1)2^d − n − d + 2. |
| Section 2, bound for the Radon number | `TopComb.MixedHelly.radon_le` | proved | If the Helly number of a subset of a k-dimensional space is at most h, then its Radon number is at most k(h − 1) + 2. |
| Theorem 1.6 | `TopComb.MixedHelly.planar` | proved | For a subset of the plane with Helly number h ≠ 4 the Radon number is h + 1. For h = 4 it is 5 or 6. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MixedHelly.helly_real_left` | [Lean file](../../lib/TopComb/MixedHelly/Projection.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.helly_integer_right` | [Lean file](../../lib/TopComb/MixedHelly/Products.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.helly_mixed` | [Lean file](../../lib/TopComb/MixedHelly/Mixed.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.helly_lattice` | [Lean file](../../lib/TopComb/MixedHelly/Parity.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.helly_iff_certificates` | [Lean file](../../lib/TopComb/MixedHelly/Inequalities.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.helly_iff_opt` | [Lean file](../../lib/TopComb/MixedHelly/Optimization.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.fractional` | [Lean file](../../lib/TopComb/MixedHelly/Fractional.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.fractional_mixed` | [Lean file](../../lib/TopComb/MixedHelly/Grid.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.piercing` | [Lean file](../../lib/TopComb/MixedHelly/Transversal.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.colored` | [Lean file](../../lib/TopComb/MixedHelly/Fractional.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.radon_integer_right` | [Lean file](../../lib/TopComb/MixedHelly/Products.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.radon_mixed` | [Lean file](../../lib/TopComb/MixedHelly/Mixed.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.radon_le` | [Lean file](../../lib/TopComb/MixedHelly/Depth.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |
| `TopComb.MixedHelly.planar` | [Lean file](../../lib/TopComb/MixedHelly/Planar.lean) | [Audit](../../lib/Audit/MixedHelly.lean) |

## Differences from the paper

The set M is the image of a map f to a finite-dimensional real vector space, and the convex sets are
the preimages of convex sets. The inclusion of a subset gives the setting of the paper. Apart from
the equivalence of (H) and (B), no statement needs a closed set.

In Proposition 1.2 the equivalence of (H) and (B) is proved for closed sets, as at the beginning of
Section 1. The proposition itself names only nonempty sets. For the plane without the origin and h =
3, condition (B) holds and (H) does not: the four half-planes x ≥ 0, x ≤ 0, y ≥ 0, y ≤ 0 have no
common point in this set, and any three of them have one.

In the fractional Helly property the family has at least as many members as the tuples. For smaller
families the binomial coefficient is 0, and the property in the text would then apply to a single
empty set.

Theorem 1.1 (1) is proved by projection of the intersections of at most n + 1 sets, the Helly number
of M, and the theorem of Helly in a fiber. The paper uses facets of a projected polytope and the
theorem of Carathéodory for cones, with the reduction to bounded polytopes in Lemma 2.1.

Theorem 1.1 (2) is proved at the 2^d corners of the unit cube at once, in place of an induction on
d. For d = 1 the sets are the unions of U × {c} and M × {1 − c}, where U is one of the given convex
sets.

The bound for ℤ^d, the colored Helly theorem and the bound r ≤ k(h − 1) + 2 are cited in the paper
and proved in the formalization.

Theorems 1.3 and 1.4 follow from a general theorem on convexity spaces with a separating family of
half-spaces. The weak form with the Helly number in Theorem 2.2 is not used.

In Theorem 1.6 the last step uses a line that separates two points of the set from the others, and
the order of slopes. The paper replaces a triangle by another one that shares no edge with the
polygon.


## Not formalized

- Lemma 2.1 on bounded full-dimensional polytopes, and Theorem 2.2, the bound of the fractional
  Helly number by the Helly number.
- The example M = {0, 1, 2, 2.5}, for which the inequality (2) is strict.
- The Radon number 6 of ℤ² and the remark that both values in Theorem 1.6 occur for h = 4. In this
  remark the text has h(ℤ × ℝ) = 5. By Theorem 1.1 the Helly number of ℤ × ℝ is 4, and from the
  context the Radon number is meant.
- The remarks on algorithms for mixed integer programs.

## Sources consulted

- arXiv:1002.0948v2 (full text)
