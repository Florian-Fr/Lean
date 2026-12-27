# On the continuous function defined on a sphere

Hidehiko Yamabe, Zuiman Yujobô, *On the continuous function defined on a sphere*, Osaka Math. J. 2
(1950), 19–22.

Source: doi:10.18910/4429 — https://doi.org/10.18910/4429

Formalized in this collection; the authors of the paper were not involved.

A continuous real function on the n-sphere has the same value at some n + 1 pairwise orthogonal
points. It follows that every bounded convex body in a Euclidean space has a circumscribed cube. The
two theorems of the paper: n + 1 orthogonal points with equal values (Section 4) and circumscribed
cubes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| First theorem, Section 4 | `TopComb.OrthogonalFrames.exists_orthonormal_eq` | proved | For every continuous f : S^n → ℝ there are n + 1 pairwise orthogonal points of S^n at which f has the same value. All n ≥ 0. |
| First theorem, Section 4, without coordinates | `TopComb.OrthogonalFrames.exists_orthonormalBasis_eq` | proved | A real function that is continuous on the unit sphere of an inner product space of finite dimension is constant on some orthonormal basis. |
| Second theorem, Section 4 | `TopComb.OrthogonalFrames.exists_circumscribed_cube` | proved | Every nonempty compact subset K of an inner product space of finite dimension lies in a cube each of whose facets contains a point of K. The side is positive if K has more than one point. Convexity is not needed. |
| Second theorem, Section 4 (compare) | `TopComb.OrthogonalFrames.inter_nonempty_of_maximal_face` | proved | If the side of this cube is positive, every maximal proper exposed face of the cube contains a point of K. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OrthogonalFrames.exists_orthonormal_eq` | [Lean file](../../lib/TopComb/OrthogonalFrames/Spheres.lean) | [Audit](../../lib/Audit/OrthogonalFrames.lean) |
| `TopComb.OrthogonalFrames.exists_orthonormalBasis_eq` | [Lean file](../../lib/TopComb/OrthogonalFrames/Spheres.lean) | [Audit](../../lib/Audit/OrthogonalFrames.lean) |
| `TopComb.OrthogonalFrames.exists_circumscribed_cube` | [Lean file](../../lib/TopComb/OrthogonalFrames/CircumscribedCube.lean) | [Audit](../../lib/Audit/OrthogonalFrames.lean) |
| `TopComb.OrthogonalFrames.inter_nonempty_of_maximal_face` | [Lean file](../../lib/TopComb/OrthogonalFrames/CircumscribedCube.lean) | [Audit](../../lib/Audit/OrthogonalFrames.lean) |

## Differences from the paper

The proof is different. The paper proves by induction on the dimension that a closed set in [0, 1] ×
S^m which meets every curve from one end to the other contains m + 1 points with the same first
coordinate and pairwise orthogonal second coordinates. Lean uses free ℤ/2-spaces for which a power
of the first Stiefel–Whitney class is not zero, also by induction on the number of points.

The paper states the second theorem for a bounded convex body. Lean assumes a nonempty compact set.
A bounded set and its closure lie in the same closed cubes, so the closure can be used for a body
that is not closed.

The paper derives the second theorem from the first by the argument of S. Kakutani, to which it
refers. Lean contains this argument: the width of K in the direction u is a continuous function of
u.


## Not formalized

- Lemma A′ and Lemma A: a closed set in the spherical shell 1 ≤ ‖p‖ ≤ 2 of ℝ^{m+1}, or in [0, 1] ×
  S^m, that meets every curve joining the two boundary spheres contains m + 1 pairwise orthogonal
  points on one sphere. They are steps of the proof in the paper and are not used in Lean.

## Sources consulted

- https://ir.library.osaka-u.ac.jp/repo/ouka/all/4429/ (repository of the University of Osaka, full
  text)
