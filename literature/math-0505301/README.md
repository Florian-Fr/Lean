# A Note on the Size of the Largest Ball Inside a Convex Polytope

Imre Bárány, Nándor Simányi, *A Note on the Size of the Largest Ball Inside a Convex Polytope*,
Period. Math. Hungar. 51 (2005), no. 2, 15–18.

Source: arXiv:math/0505301 — https://arxiv.org/abs/math/0505301

Formalized in this collection; the authors of the paper were not involved.

Take the unit vectors in the directions of all nonzero vectors with coordinates -1, 0 and 1. The
paper determines the exact radius of the largest ball in their convex hull, and the asymptotic value
of this radius for large dimensions. The Theorem with the bounds and the asymptotic value in the
introduction, and Lemmas 1 to 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem | `TopComb.signVectorHullRadius_eq` | proved | The largest radius s_m of a ball in the polytope is (∑_{k=1}^m (√k + √(k-1))⁻²)^(-1/2). |
| Theorem, attained radius | `TopComb.isGreatest_radius_signVectorHull` | proved | The radius is attained, with all centers admitted. |
| Introduction, the center | `TopComb.center_eq_zero_of_closedBall_subset` | proved | A largest ball in the polytope is centered at the origin. |
| Introduction, the ball about the origin | `TopComb.closedBall_signVectorHullRadius_subset` | proved | The ball of radius s_m about the origin lies in the polytope. |
| Introduction, lower bound | `TopComb.log_div_four_lt_signVectorHullRadius` | proved | (log m)/4 < s_m⁻². |
| Introduction, upper bound | `TopComb.signVectorHullRadius_lt_log_div_four_add` | proved | s_m⁻² < (log m)/4 + 5/4. |
| Abstract, asymptotic value | `TopComb.isEquivalent_signVectorHullRadius` | proved | s_m is asymptotically equal to 2/√(log m). |
| Lemma 1 | `TopComb.image_signVectorHull` | proved | The polytope is invariant under the symmetries of the cube. |
| Lemma 1, the group | `TopComb.mem_cubeSymmetries_iff` | proved | The linear isometries that map the cube onto itself are the signed permutations of the coordinates. |
| Lemma 2 | `TopComb.prefixSimplex_eq` | proved | The simplex with the vertices (e_1 + … + e_k)/√k is the face with the outer normal vector (√i - √(i-1))_i. |
| Lemma 2, linear independence | `TopComb.linearIndependent_prefixVector` | proved | The vertices of this simplex are linearly independent. |
| Lemma 2, facet | `TopComb.prefixSimplex_mem_polytopeFacets` | proved | This simplex is a facet. |
| Lemma 3 | `TopComb.mem_polytopeFacets_signVectorHull_iff` | proved | A set is a facet of the polytope if and only if a symmetry of the cube maps it onto this simplex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.signVectorHullRadius_eq` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHullBalls.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.isGreatest_radius_signVectorHull` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHullBalls.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.center_eq_zero_of_closedBall_subset` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHullBalls.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.closedBall_signVectorHullRadius_subset` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHullBalls.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.log_div_four_lt_signVectorHullRadius` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHullBalls.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.signVectorHullRadius_lt_log_div_four_add` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHullBalls.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.isEquivalent_signVectorHullRadius` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHullBalls.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.image_signVectorHull` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHull.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.mem_cubeSymmetries_iff` | [Lean file](../../lib/TopComb/Polytopes/CubeSymmetries.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.prefixSimplex_eq` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHull.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.linearIndependent_prefixVector` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHull.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.prefixSimplex_mem_polytopeFacets` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHull.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |
| `TopComb.mem_polytopeFacets_signVectorHull_iff` | [Lean file](../../lib/TopComb/Polytopes/SignVectorHull.lean) | [Audit](../../lib/Audit/SignVectorHull.lean) |

## Differences from the paper

The statements include the dimension m = 1; the paper assumes m ≥ 2.

Lemma 3 is stated for facets, the faces that the proof in the paper treats.

The group consists of the linear isometries that map the cube onto itself.


## Not formalized

- Remark 1 on the triangulation of space by cones and Remark 2 on the comparison with other
  arrangements of points.

## Sources consulted

- arXiv:math/0505301v2 (full text)
