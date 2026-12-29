# A further generalization of the colourful Carathéodory theorem

Frédéric Meunier, Antoine Deza, *A further generalization of the colourful Carathéodory theorem*,
arXiv (2011).

Source: arXiv:1107.3380 — https://arxiv.org/abs/1107.3380

Formalized in this collection; the authors of the paper were not involved.

Given d + 1 sets of points in ℝᵈ, one for each color, the colorful Carathéodory theorem of Bárány
gives a simplex with one vertex of each color that contains the origin, if the origin lies in the
convex hull of each set. The paper proves this under weaker conditions: a condition on rays from the
points of a third color, a condition on half-spaces for points in general position, and a condition
on lines in the plane. One such simplex forces at least as many of them as the smallest set has
points. Theorems 1.3, 1.4 and 1.5, the version of Theorem 1.4 with a weaker position assumption,
Proposition 3.1 and Corollary 3.2. For the algorithm of Section 3.3, each step and the termination
are formalized with a search over all candidates.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.RayCaratheodory.ray_theorem` | proved | Let d + 1 nonempty finite sets of points be given in a Euclidean space of dimension d. For any two of them let there be a third one such that for each of its points x the ray from x through the origin meets the convex hull of the two sets in a point other than x. Then one can choose a point of each set such that the origin lies in the convex hull of the chosen points. |
| Theorem 1.3, sets of vertices | `TopComb.RayCaratheodory.ray_sets` | proved | If the sets in Theorem 1.3 are pairwise disjoint, there is a set of points that has exactly one point in common with each of them and has the origin in its convex hull. |
| Theorem 1.4 | `TopComb.RayCaratheodory.general_position` | proved | The same conclusion holds if the points are in general position with the origin and, for each choice of d points from all sets but one, the open half-space with the origin bounded by their hyperplane contains a point of the union of this set and any other one. |
| Theorem 1.4, linearly independent choices | `TopComb.RayCaratheodory.transversal_theorem` | proved | In Theorem 1.4 it is enough that any d points from different sets are linearly independent. |
| Section 1, weaker position assumption | `TopComb.RayCaratheodory.half_space` | proved | In Theorem 1.4 it is enough that some d points from different sets are linearly independent. The condition on half-spaces is needed only for such choices of points. |
| Section 1, weaker position assumption, sets of vertices | `TopComb.RayCaratheodory.half_space_sets` | proved | The previous statement for pairwise disjoint sets, with a set of points that has exactly one point in common with each of them. |
| Section 2.2, rays and half-spaces | `TopComb.RayCaratheodory.Rays.halfSpace` | proved | The condition on rays in Theorem 1.3 implies the condition on half-spaces in Theorem 1.4. |
| Section 1, half-spaces | `TopComb.RayCaratheodory.height_one` | proved | A point lies in the affine hull of the vectors of a basis if and only if the sum of its coordinates in this basis is 1. |
| Theorem 1.5 | `TopComb.RayCaratheodory.Plane.planar` | proved | Let three nonempty finite sets be given in the plane such that no two points of different sets are collinear with the origin. If for each point x of one set the line through x and the origin meets the convex hull of the union of the other two sets, then some triangle with one vertex from each set contains the origin. |
| Theorem 1.5, sets of vertices | `TopComb.RayCaratheodory.planar_sets` | proved | The previous statement for pairwise disjoint sets, with a set of points that has exactly one point in common with each of them. |
| Section 2.3, short circuits | `TopComb.RayCaratheodory.short_circuit` | proved | Let the edges of a finite complete multipartite graph be directed such that each vertex has an incoming edge. Then there is a directed triangle, or a directed circuit of length four in which opposite vertices lie in the same class. |
| Proposition 3.1 | `TopComb.RayCaratheodory.another` | proved | If two points are given for each of d + 1 colors in dimension d and one choice of a point for each color has the origin in its convex hull, then there is another choice with this property. |
| Proposition 3.1, larger sets | `TopComb.RayCaratheodory.second` | proved | The same holds for finite sets with at least two points each. |
| Corollary 3.2 | `TopComb.RayCaratheodory.multiplicity` | proved | If one choice of a point from each of d + 1 finite sets has the origin in its convex hull, then the number of such choices is at least the number of points in the smallest set. |
| Corollary 3.2, one whole color | `TopComb.RayCaratheodory.full_colour` | proved | If one choice has the origin in its convex hull, then there is a color such that each of its points belongs to a choice with this property. The sets can be infinite. |
| Corollary 3.2, sets of vertices | `TopComb.RayCaratheodory.Separated.card` | proved | For pairwise disjoint sets, different choices have different sets of points, so that the count in Corollary 3.2 is a count of sets. |
| Section 3.3, exchange | `TopComb.RayCaratheodory.exchange` | proved | Given a positive combination of a basis, one replacement for each basis vector and a further point, some of the basis vectors can be replaced such that the origin lies in the convex hull of the new vectors and the further point, or the same vector is a nonnegative combination of the new vectors with a positive coefficient at a replacement. |
| Section 3.3, choice of the ray | `TopComb.RayCaratheodory.regular_direction` | proved | For d linearly independent points of different colors there is a ray from the origin through the interior of their simplex that avoids the spans of all linearly dependent d-tuples of the given points. |
| Section 3.3, one step | `TopComb.RayCaratheodory.pivot` | proved | For a simplex with d vertices of different colors that is met by the ray, there is a choice with the origin in its convex hull or another such simplex further along in the order of the search, with vertices among the old ones and points of the open half-space. |
| Section 3.3, order on the ray | `TopComb.RayCaratheodory.Earlier.before` | proved | Each step of the search leads to a simplex that the ray meets before the current one. |
| Section 3.3, termination | `TopComb.RayCaratheodory.search_correct` | proved | The search ends after at most as many steps as there are remaining simplices with d vertices, and it returns a choice of one point for each color with the origin in its convex hull. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RayCaratheodory.ray_theorem` | [Lean file](../../lib/TopComb/RayCaratheodory/Rays.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.ray_sets` | [Lean file](../../lib/TopComb/RayCaratheodory/Sets.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.general_position` | [Lean file](../../lib/TopComb/RayCaratheodory/Geometry.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.transversal_theorem` | [Lean file](../../lib/TopComb/RayCaratheodory/Rays.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.half_space` | [Lean file](../../lib/TopComb/RayCaratheodory/Search.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.half_space_sets` | [Lean file](../../lib/TopComb/RayCaratheodory/Sets.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.Rays.halfSpace` | [Lean file](../../lib/TopComb/RayCaratheodory/Faces.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.height_one` | [Lean file](../../lib/TopComb/RayCaratheodory/Geometry.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.Plane.planar` | [Lean file](../../lib/TopComb/RayCaratheodory/Plane.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.planar_sets` | [Lean file](../../lib/TopComb/RayCaratheodory/Sets.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.short_circuit` | [Lean file](../../lib/TopComb/RayCaratheodory/Cycles.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.another` | [Lean file](../../lib/TopComb/RayCaratheodory/Multiplicity.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.second` | [Lean file](../../lib/TopComb/RayCaratheodory/Multiplicity.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.multiplicity` | [Lean file](../../lib/TopComb/RayCaratheodory/Multiplicity.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.full_colour` | [Lean file](../../lib/TopComb/RayCaratheodory/Multiplicity.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.Separated.card` | [Lean file](../../lib/TopComb/RayCaratheodory/Sets.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.exchange` | [Lean file](../../lib/TopComb/RayCaratheodory/Exchange.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.regular_direction` | [Lean file](../../lib/TopComb/RayCaratheodory/Generic.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.pivot` | [Lean file](../../lib/TopComb/RayCaratheodory/Pivot.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.Earlier.before` | [Lean file](../../lib/TopComb/RayCaratheodory/Geometry.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |
| `TopComb.RayCaratheodory.search_correct` | [Lean file](../../lib/TopComb/RayCaratheodory/Search.lean) | [Audit](../../lib/Audit/RayCaratheodory.lean) |

## Differences from the paper

The sets are nonempty, and a colorful simplex is given by a choice of one point for each color, also
if a point has several colors. For pairwise disjoint sets there are versions with sets of points as
in the paper.

In general position, Theorem 1.4 is proved with a ray and a nearest simplex, as in the paper. The
next simplex is found with a linear complementarity problem, whose solution rests on the fixed point
theorem of Brouwer. The paper counts intersections of the ray with a pseudomanifold modulo two.

For Theorem 1.3 in degenerate position, the formal proof starts with a point of least norm in the
convex hulls of all choices and compares the distances of two unused colors from a supporting
hyperplane. The paper iterates a map on sets of colors until it reaches a fixed set.

In Theorem 1.5 the circuit of length four is treated with an identity of determinants. The paper
counts signed intersections of a ray with a closed curve.

Proposition 3.1 is proved with the same linear complementarity problem and without general position.
The paper follows a path in a graph with vertices of degree one and two.

For Corollary 3.2 it is shown that all points of some color occur. The paper applies Proposition 3.1
once for each further index.

Theorem 1.4 is formalized with a consequence of general position: any d points from different sets
are affinely independent together with the origin. Theorem 1.5 uses only pairs of points of
different colors.


## Not formalized

- The path of exchanges in Section 3.3. In the formal search each step tests all choices of points
  and all simplices with d vertices.
- The implementation of the tests for real numbers. The paper does not state a bound for the number
  of steps.
- The remarks in Section 3.1 on the complexity classes TFNP and PPA, and the remark in Section 1
  that the condition of Theorem 1.3 can be tested in polynomial time.
- The remark in Section 3.2 that the least number of colorful simplices under the condition of
  Theorem 1.4 is d + 1.
- The examples in the figures that separate the conditions of the theorems, and the separate
  statement for four sets in the plane in Section 2.2.
- Theorems 1.1 and 1.2, which the paper quotes from Bárány, from Arocha et al. and from Holmsen et
  al., are not part of these files. The library contains them with these sources.

## Sources consulted

- arXiv:1107.3380v5 (full text)
