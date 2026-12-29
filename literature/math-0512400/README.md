# A quadratic lower bound for colourful simplicial depth

Tamon Stephen, Hugh Thomas, *A quadratic lower bound for colourful simplicial depth*, arXiv (2005).

Source: arXiv:math/0512400 — https://arxiv.org/abs/math/0512400

Formalized in this collection; the authors of the paper were not involved.

A point in the convex hull of each of d + 1 sets of d + 1 points in d-dimensional space lies in at
least ⌊(d+2)²/4⌋ simplices with one vertex from each set. So the least colorful simplicial depth of
such a point grows at least quadratically in d. Theorem 1 and the statement of the abstract.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.ColourfulDepth.quadratic_minimum` | proved | The least colorful simplicial depth of a point in the convex hull of each class is at least ⌊(d+2)²/4⌋, for all families of d + 1 classes of d + 1 distinct points in ℝ^d. |
| Abstract | `TopComb.ColourfulDepth.quadratic_lower` | proved | Every point in the convex hull of each of d + 1 classes of d + 1 points in ℝ^d lies in at least ⌊(d+2)²/4⌋ closed simplices with one vertex from each class. The points of a class may coincide. |
| The bound of Sarrabezolles at a general point | `TopComb.ColourfulDepth.sharp_lower_at` | proved | Such a point lies in at least d² + 1 of these simplices. |
| Section 2, reduction to the origin | `TopComb.ColourfulDepth.depthAt_translate` | proved | The colorful simplicial depth of p is the colorful simplicial depth of the origin after translation by -p. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ColourfulDepth.quadratic_minimum` | [Lean file](../../lib/TopComb/ColourfulDepth/Quadratic.lean) | [Audit](../../lib/Audit/QuadraticDepth.lean) |
| `TopComb.ColourfulDepth.quadratic_lower` | [Lean file](../../lib/TopComb/ColourfulDepth/Quadratic.lean) | [Audit](../../lib/Audit/QuadraticDepth.lean) |
| `TopComb.ColourfulDepth.sharp_lower_at` | [Lean file](../../lib/TopComb/ColourfulDepth/Quadratic.lean) | [Audit](../../lib/Audit/QuadraticDepth.lean) |
| `TopComb.ColourfulDepth.depthAt_translate` | [Lean file](../../lib/TopComb/ColourfulDepth/Quadratic.lean) | [Audit](../../lib/Audit/QuadraticDepth.lean) |

## Differences from the paper

The formal proof does not follow the paper. It deduces the theorem from the later bound d² + 1 of
Sarrabezolles (arXiv:1402.3413), which the library contains with a proof, after a translation of the
point to the origin.

The paper counts simplices with cones that cover the sphere, for sets of points in deformed cross
position. This argument is not formalized.

Dimension zero is included.


## Not formalized

- Lemma 3 on points in deformed cross position, and the proof of Theorem 1 with this lemma.
- The comparisons with other bounds in Remarks 4 and 5.

## Sources consulted

- arXiv:math/0512400v2 (full text)
