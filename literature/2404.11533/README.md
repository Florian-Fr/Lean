# Improved Tverberg theorems for certain families of polytopes

Pablo Soberón, Shira Zerbib, *Improved Tverberg theorems for certain families of polytopes*,
preprint (2024).

Source: arXiv:2404.11533 — https://arxiv.org/abs/2404.11533

Formalized in this collection; the authors of the paper were not involved.

Every continuous map from a polytope of large dimension to ℝ^d sends some r disjoint faces to sets
with a common point, if r is a prime power. For cross-polytopes, polytopes with faces of small
diameter, neighborly polytopes and, for d = 1, polytopes whose graph has no triangle, a smaller
dimension is sufficient. One tool is a theorem on points of a great circle at which a map has equal
values. Theorem 1.2 for continuous maps, Theorem 2.2 for odd primes, Theorem 3.1, Corollary 3.3 in a
modified form, Theorem 3.6, Proposition 4.1, Corollary 4.2 and Theorem 5.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2, continuous maps | `TopComb.PolytopeTverberg.exists_disjoint_faces_of_isPrimePow` | proved | For a prime power r and a polytope of dimension at least (d + 1)(r - 1) every continuous map to ℝ^d sends some r pairwise disjoint faces to sets with a common point. |
| Theorem 1.2, d = 1 | `TopComb.PolytopeTverberg.exists_disjoint_faces_real` | proved | For real functions the same holds for every r. |
| Theorem 2.2, odd primes | `TopComb.PolytopeTverberg.IsCrossPolytope.div_factorial_le_ncard_tverbergFaces` | proved | For an odd prime r and a cross-polytope of dimension m ≥ 1 + (r - 1)(d + 1)/2 there are at least ((r - 1)/2)^(m - 1)/r! sets of r disjoint faces that avoid a given vertex and have images with a common point. |
| Theorem 3.1 | `TopComb.PolytopeTverberg.exists_disjoint_faces_of_prime` | proved | For a prime r and a polytope of dimension at least (r - 1)d + 2 whose proper faces have diameter less than π/r there are r pairwise disjoint proper faces whose images have a common point. |
| Theorem 3.1, a better bound | `TopComb.PolytopeTverberg.exists_disjoint_faces_of_odd_prime` | proved | For an odd prime r the dimension (r - 1)d/2 + 2 is sufficient. |
| Corollary 3.3, modified | `TopComb.PolytopeTverberg.exists_disjoint_faces_of_le_prime` | proved-weaker | For every r and every prime p ≥ r, dimension at least (p - 1)d + 2 and faces of diameter less than π/p are sufficient. |
| Corollary 3.3, large r | `TopComb.PolytopeTverberg.eventually_exists_disjoint_faces` | proved-weaker | For every ε > 0 and all large r, dimension at least (1 + ε)rd/2 + 2 and faces of diameter less than π/((1 + ε)r) are sufficient. |
| Theorem 3.6 | `TopComb.PolytopeTverberg.exists_greatCircle_angle_le` | proved | For a prime p and m ≥ d(p - 1) + 1 every continuous map from S^m to ℝ^d has the same value at p points of a great circle with pairwise distance at least 2π/p. |
| Theorem 3.6, a better bound | `TopComb.PolytopeTverberg.exists_isEquallySpaced_of_odd` | proved | For an odd prime p the condition m ≥ d(p - 1)/2 + 1 is sufficient, and the points are equally spaced. |
| Proposition 4.1 | `TopComb.PolytopeTverberg.IsNeighborly.exists_disjoint_faces` | proved | For an affine map on a (d + 1)-neighborly polytope with at least (r - 1)(d + 1) + 1 vertices there are r pairwise disjoint faces whose images have a common point. |
| Corollary 4.2 | `TopComb.PolytopeTverberg.exists_disjoint_faces_cyclicPolytope` | proved | For an affine map on a cyclic polytope of dimension at least 2(d + 1) with at least (r - 1)(d + 1) + 1 vertices there are r pairwise disjoint faces whose images have a common point. |
| Theorem 5.1 | `TopComb.PolytopeTverberg.exists_disjoint_faces_of_cliqueFree` | proved | For a continuous real function on a polytope of dimension at least r whose graph has no triangle there are r pairwise disjoint faces whose images have a common point. |
| Theorem 5.1, the cube | `TopComb.PolytopeTverberg.exists_disjoint_faces_cube` | proved | The case of the cube of dimension at least r. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_of_isPrimePow` | [Lean file](../../lib/TopComb/PolytopeTverberg/PrimePower.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_real` | [Lean file](../../lib/TopComb/PolytopeTverberg/PrimePower.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.IsCrossPolytope.div_factorial_le_ncard_tverbergFaces` | [Lean file](../../lib/TopComb/PolytopeTverberg/CrossPolytope.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_of_prime` | [Lean file](../../lib/TopComb/PolytopeTverberg/SmallFaces.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_of_odd_prime` | [Lean file](../../lib/TopComb/PolytopeTverberg/SmallFaces.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_of_le_prime` | [Lean file](../../lib/TopComb/PolytopeTverberg/SmallFaces.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.eventually_exists_disjoint_faces` | [Lean file](../../lib/TopComb/PolytopeTverberg/SmallFaces.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_greatCircle_angle_le` | [Lean file](../../lib/TopComb/PolytopeTverberg/GreatCircles.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_isEquallySpaced_of_odd` | [Lean file](../../lib/TopComb/PolytopeTverberg/GreatCircles.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.IsNeighborly.exists_disjoint_faces` | [Lean file](../../lib/TopComb/PolytopeTverberg/Neighborly.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_cyclicPolytope` | [Lean file](../../lib/TopComb/PolytopeTverberg/Neighborly.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_of_cliqueFree` | [Lean file](../../lib/TopComb/PolytopeTverberg/TriangleFree.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_cube` | [Lean file](../../lib/TopComb/PolytopeTverberg/TriangleFree.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |

## Differences from the paper

Theorem 3.6 is proved with the unit sphere of ℂ^(m + 1) in place of the Stiefel manifold. For odd
primes this gives about half of the dimension in Theorems 3.1 and 3.6.

Theorem 2.2 is stated for odd primes. For r = 2, d = 1 and m = 2 a function can be injective on the
two edges of a square that avoid the given vertex.

In Corollary 3.3 the bound for the diameter of the faces depends on the prime p ≥ r to which Theorem
3.1 is applied.

For Theorem 1.2 a continuous map from the simplex to the polytope that separates disjoint faces
replaces the theorem of Grünbaum on refinements.

Proposition 4.1 and Corollary 4.2 hold for every r ≥ 1.


## Not formalized

- Theorem 1.2 for affine maps if d ≥ 2 and r is not a prime power.
- Corollaries 3.2 and 3.4 on iterated barycentric subdivisions.
- Example 3.5 on polytopes from packings of the sphere.

## Sources consulted

- arXiv:2404.11533v2 (full text)
