# The VC-dimension of k-vertex d-polytopes

Andrey Kupavskii, *The VC-dimension of k-vertex d-polytopes*, Combinatorica 40 (2020), 869–874.

Source: arXiv:2004.04841 — https://arxiv.org/abs/2004.04841

Formalized in this collection; the authors of the paper were not involved.

Long and Warmuth asked whether the VC dimension of the class of polytopes with at most k vertices in
d-dimensional space is polynomial in d. The paper answers this in the affirmative with the bound
8d²k log₂ k. The upper bound for k ≥ 2, the case k = 1, and Claim 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2, for k ≥ 2 | `TopComb.VCDimension.card_le_of_isShattered_vertexPolytopes` | proved | For d ≥ 1 and k ≥ 2 every finite set shattered by the convex hulls of at most k points of ℝ^d has at most 8d²k log₂ k elements. |
| Theorem 2, in terms of the dimension | `TopComb.VCDimension.vcDimLE_vertexPolytopes` | proved | For d ≥ 1 and k ≥ 2 the VC dimension is at most the integer part of 8d²k log₂ k. |
| The case k = 1 | `TopComb.VCDimension.not_vcDimLE_zero_vertexPolytopes_one` | proved | For k = 1 the class shatters a point, so its VC dimension is not 0, the value of the bound. |
| The cases k = 2 and d = 1 | `TopComb.VCDimension.card_le_two_of_isShattered` | proved | If k ≤ 2 or d ≤ 1, then a shattered set has at most two points. |
| Claim 1, for affinely independent points | `TopComb.VCDimension.mem_convexHull_iff_sign_det` | proved | A point lies in a simplex if and only if all determinants with the point in place of a vertex are zero or have the sign of the determinant of the simplex. |
| Claim 1, for arbitrary points | `TopComb.VCDimension.exists_det_eq_zero_notMem_convexHull` | proved | For d ≥ 2 there are d + 1 points and a point outside of their convex hull such that all these determinants are zero. |
| The convex hull of k points | `TopComb.VCDimension.mem_convexHull_range_iff_exists_det` | proved | The points of the convex hull of k points are determined by the signs of determinants for the k points and the vertices of a fixed simplex. |
| Theorem 3, with another constant | `TopComb.RealAlg.ncard_signPatterns_le` | proved | A family of n ≥ m real polynomials of degree at most D in m variables has at most (32eDn/m)^m sign patterns. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.VCDimension.card_le_of_isShattered_vertexPolytopes` | [Lean file](../../lib/TopComb/VCDimension/VertexPolytopes.lean) | [Audit](../../lib/Audit/VertexPolytopes.lean) |
| `TopComb.VCDimension.vcDimLE_vertexPolytopes` | [Lean file](../../lib/TopComb/VCDimension/VertexPolytopes.lean) | [Audit](../../lib/Audit/VertexPolytopes.lean) |
| `TopComb.VCDimension.not_vcDimLE_zero_vertexPolytopes_one` | [Lean file](../../lib/TopComb/VCDimension/VertexPolytopes.lean) | [Audit](../../lib/Audit/VertexPolytopes.lean) |
| `TopComb.VCDimension.card_le_two_of_isShattered` | [Lean file](../../lib/TopComb/VCDimension/VertexPolytopes.lean) | [Audit](../../lib/Audit/VertexPolytopes.lean) |
| `TopComb.VCDimension.mem_convexHull_iff_sign_det` | [Lean file](../../lib/TopComb/VCDimension/VertexPolytopes.lean) | [Audit](../../lib/Audit/VertexPolytopes.lean) |
| `TopComb.VCDimension.exists_det_eq_zero_notMem_convexHull` | [Lean file](../../lib/TopComb/VCDimension/VertexPolytopes.lean) | [Audit](../../lib/Audit/VertexPolytopes.lean) |
| `TopComb.VCDimension.mem_convexHull_range_iff_exists_det` | [Lean file](../../lib/TopComb/VCDimension/VertexPolytopes.lean) | [Audit](../../lib/Audit/VertexPolytopes.lean) |
| `TopComb.RealAlg.ncard_signPatterns_le` | [Lean file](../../lib/TopComb/RealAlg/SignPatterns.lean) | [Audit](../../lib/Audit/VertexPolytopes.lean) |

## Differences from the paper

The theorem is stated for k ≥ 2. For k = 1 the number 8d²k log₂ k is 0, while the class of single
points has VC dimension 1. The last estimate in the paper is carried out for d, k ≥ 3.

Claim 1 is used for affinely independent points. If the points of a tuple are affinely dependent,
the signs of the determinants need not determine the convex hull. The formal proof completes every
affinely independent subset of the k points by vertices of a fixed simplex and uses the determinants
for these points as well.

The number of polynomials is (k + 1)^(d + 1)((d + 1)t + 1) for a set of t points, and the bound for
the number of sign patterns has the constant 32e in place of 50. The constant 8 in the theorem is
unchanged.

The cases k = 2 and d = 1 are treated separately, since the sets of the class are then contained in
lines.

The class contains the empty set, the convex hull of no points.


## Not formalized

- The sketch of a lower bound of order dk after the theorem.
- The theorem of Blumer, Ehrenfeucht, Haussler and Warmuth on intersections, quoted as Theorem 1.

## Sources consulted

- arXiv:2004.04841v2 (full text)
