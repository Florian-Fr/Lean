# Realization of the Stasheff polytope

Jean-Louis Loday, *Realization of the Stasheff polytope*, Arch. Math. 83 (2004), 267–278 (2002).

Source: arXiv:math/0212126 — https://arxiv.org/abs/math/0212126

Formalized in this collection; the authors of the paper were not involved.

Integer coordinates for the vertices of the associahedron: products of numbers of leaves in planar
binary trees. The realization theorem (Theorem 1.1) with the coordinates of the vertices, and the
orientation of the edges of the associahedron (Proposition 2.9).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, faces | `TopComb.Polytopes.tightSystem_associahedron` | proved | The nonempty faces of the polytope correspond to the dissections of a convex polygon with m + 2 vertices. Each face is given by the inequalities of its diagonals. |
| Theorem 1.1, coordinates of the vertices | `TopComb.Subdivisions.triangulationEquiv_apply` | proved | The vertex that belongs to a triangulation has the coordinate (j − l)(r − j) with the number j, where l, j, r are the vertices of the triangle with middle vertex j. |
| Theorem 1.1, dimension | `TopComb.Polytopes.affineDim_associahedron` | proved | The polytope in m-dimensional space has dimension m − 1. |
| Proposition 2.9 for the associahedron | `TopComb.Subdivisions.isUpFlip_iff_lt` | proved | For a linear functional with strictly decreasing coefficients the oriented edges are the covering relations of the Tamari order. |
| Number of vertices | `TopComb.Polytopes.ncard_extremePoints_associahedron` | proved | The polytope has as many vertices as the Catalan number with index m. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.tightSystem_associahedron` | [Lean file](../../lib/TopComb/Polytopes/Associahedron.lean) | [Audit](../../lib/Audit/PermutohedraAssociahedra.lean) |
| `TopComb.Subdivisions.triangulationEquiv_apply` | [Lean file](../../lib/TopComb/Subdivisions/LodayCoordinates.lean) | [Audit](../../lib/Audit/PointConfigurations.lean) |
| `TopComb.Polytopes.affineDim_associahedron` | [Lean file](../../lib/TopComb/Polytopes/Associahedron.lean) | [Audit](../../lib/Audit/PermutohedraAssociahedra.lean) |
| `TopComb.Subdivisions.isUpFlip_iff_lt` | [Lean file](../../lib/TopComb/Subdivisions/LodayCoordinates.lean) | [Audit](../../lib/Audit/PointConfigurations.lean) |
| `TopComb.Polytopes.ncard_extremePoints_associahedron` | [Lean file](../../lib/TopComb/Polytopes/Associahedron.lean) | [Audit](../../lib/Audit/PermutohedraAssociahedra.lean) |

## Differences from the paper

The paper defines the polytope as the convex hull of the points M(t) for the planar binary trees t
with n + 1 leaves. Lean defines it as a Minkowski sum of the simplices of all intervals and computes
its vertices. It is the convex hull of these vertices.

Lean uses triangulations of a convex polygon in place of planar binary trees. The factors j − l and
r − j are the numbers of leaves on the left and on the right of a vertex of the tree.

The paper truncates the permutohedron. Lean does not use the permutohedron.


## Not formalized

- Proposition 1.2: the associahedron contains the permutohedron, and a description of the common
  vertices.
- Proposition 2.9 for the cube and for the comparison of the three polytopes.

## Sources consulted

- https://arxiv.org/abs/math/0212126v1 (full text; Theorem 1.1, Propositions 1.2, 2.6 and 2.9)
