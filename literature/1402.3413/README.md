# The colourful simplicial depth conjecture

Pauline Sarrabezolles, *The colourful simplicial depth conjecture*, arXiv (2014).

Source: arXiv:1402.3413 — https://arxiv.org/abs/1402.3413

Formalized in this collection; the authors of the paper were not involved.

Given are d + 1 sets of d + 1 points in d-dimensional space, each with the origin in its convex
hull. Then at least d² + 1 simplices with at most one vertex in each set contain the origin, and
this number is best possible. This was conjectured by Deza, Huang, Stephen and Terlaky. The proof
uses a lower bound for the number of edges of octahedral systems. Theorems 1 and 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.ColourfulDepth.least_depth` | proved | For d ≥ 1 the least number of colorful simplices that contain the origin is d² + 1, among all families of d + 1 classes of d + 1 distinct points in ℝ^d with the origin in the convex hull of each class. The number is also attained with the origin in the interior of each hull. |
| Theorem 1, lower bound for full simplices | `TopComb.ColourfulDepth.lower` | proved | At least d² + 1 of the choices of one point from each class have the origin in their convex hull. The points of a class may coincide. |
| Theorem 1, sharpness | `TopComb.ColourfulDepth.regular_example` | proved | For every d ≥ 1 there is a configuration in general position in which exactly d² + 1 choices of one point from each class have the origin in their convex hull. |
| Theorem 2 | `TopComb.ColourfulDepth.EvenBoxes.card_lower` | proved | An octahedral system with n ≥ 2 classes of n vertices, in which at least k ≥ 1 classes are covered, has at least k(n - 2) + 2 edges. |
| Section 2.1, the Octahedron Lemma | `TopComb.ColourfulDepth.octahedron` | proved | For a configuration in general position the choices whose convex hull contains the origin form a sum modulo two of umbrellas. |
| Reduction to general position | `TopComb.ColourfulDepth.perturb` | proved | A configuration with the origin in the convex hull of each class can be moved to general position, with the origin in the interior of each hull, such that no new choice contains the origin. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ColourfulDepth.least_depth` | [Lean file](../../lib/TopComb/ColourfulDepth/Simplices.lean) | [Audit](../../lib/Audit/ColourfulDepth.lean) |
| `TopComb.ColourfulDepth.lower` | [Lean file](../../lib/TopComb/ColourfulDepth/Depth.lean) | [Audit](../../lib/Audit/ColourfulDepth.lean) |
| `TopComb.ColourfulDepth.regular_example` | [Lean file](../../lib/TopComb/ColourfulDepth/Axes.lean) | [Audit](../../lib/Audit/ColourfulDepth.lean) |
| `TopComb.ColourfulDepth.EvenBoxes.card_lower` | [Lean file](../../lib/TopComb/ColourfulDepth/Boxes.lean) | [Audit](../../lib/Audit/ColourfulDepth.lean) |
| `TopComb.ColourfulDepth.octahedron` | [Lean file](../../lib/TopComb/ColourfulDepth/Parity.lean) | [Audit](../../lib/Audit/ColourfulDepth.lean) |
| `TopComb.ColourfulDepth.perturb` | [Lean file](../../lib/TopComb/ColourfulDepth/Perturb.lean) | [Audit](../../lib/Audit/ColourfulDepth.lean) |

## Differences from the paper

The points carry their color as a label, as in the passage to octahedral systems in Section 2.1. The
points of one class are distinct. The statement does not say that points of different classes are
distinct.

The formal statement counts all colorful simplices, also those with fewer than d + 1 vertices. The
lower bound holds already for the simplices with one vertex from each class.

A perturbation reduces the lower bound to configurations in general position. The parity condition
of the Octahedron Lemma is applied only there.

The Octahedron Lemma and the upper bound d² + 1, which the paper quotes from the literature, are
proved. The example has d classes on the coordinate axes and one simplex.

The proof of Theorem 2 follows the induction in Section 3. An octahedral system is written as a sum
of umbrellas by one formula for all boxes with a fixed corner, in place of the induction in Lemma 3.
The estimate with a graph without cycles in Proposition 4 is replaced by projections along
coordinate directions.


## Not formalized

- The lemmas and propositions of Sections 2 and 3 as separate statements in the form of the paper.
- The earlier lower bounds that the introduction quotes.

## Sources consulted

- arXiv:1402.3413v2 (full text)
