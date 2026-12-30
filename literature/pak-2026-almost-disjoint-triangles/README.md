# Quadratically many almost disjoint triangles in three dimensions

Igor Pak, *Quadratically many almost disjoint triangles in three dimensions*, research note,
hexagon:2612.06757v2 (2026).

Source: https://hexagonmath.org/pdf/2612.06757v2 — https://hexagonmath.org/pdf/2612.06757v2

Formalized in this collection; the authors of the paper were not involved.

Two closed triangles in three-space are almost disjoint if they are disjoint or meet in a single
common vertex. The note constructs n points in three-space that span ⌊(n² + 3)/12⌋ pairwise almost
disjoint triangles, all with angles arbitrarily close to 60°. This disproves conjectures of Kalai
and of Solymosi and Wong that the number is o(n²). Theorem 1.1 and the remark on general position at
the end of Section 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles` | proved | For n ≥ 3 and ε > 0 there are n points in three-space and ⌊(n² + 3)/12⌋ triangles with vertices among them and pairwise distinct convex hulls, each nondegenerate with all angles within ε of π/3, any two of them almost disjoint. |
| Section 2, counting | `TopComb.AlmostDisjointTriangles.card_cells` | proved | For \|m − r\| ≤ 1, keeping the r diagonals nearest the main diagonal of an m × m array leaves ⌊((2m + r)² + 3)/12⌋ cells. |
| Section 2, almost disjointness | `TopComb.AlmostDisjointTriangles.almostDisjoint_cells` | proved | For a small parameter the triangles of the array are pairwise almost disjoint. |
| Section 2, separation | `TopComb.AlmostDisjointTriangles.separate` | proved | The inequalities on coordinates that separate two cones in the proof of almost disjointness. |
| Section 2, angles | `TopComb.AlmostDisjointTriangles.eventually_near` | proved | As the parameter tends to zero each triangle of the array has all angles within ε of π/3. |
| Section 2, general position | `TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles_generalPosition` | proved | The points in Theorem 1.1 can be chosen so that every subset of at most four of them is affinely independent. |
| Section 2, perturbation | `TopComb.AlmostDisjointTriangles.exists_generalPosition` | proved | A finite set can be moved by a map arbitrarily close to the identity, injective on the set, into general position. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles` | [Lean file](../../lib/TopComb/Geometry/AlmostDisjointTriangles.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.AlmostDisjointTriangles.card_cells` | [Lean file](../../lib/TopComb/Geometry/AlmostDisjointTrianglesArray.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.AlmostDisjointTriangles.almostDisjoint_cells` | [Lean file](../../lib/TopComb/Geometry/AlmostDisjointTrianglesGeometry.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.AlmostDisjointTriangles.separate` | [Lean file](../../lib/TopComb/Geometry/AlmostDisjointTrianglesSeparation.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.AlmostDisjointTriangles.eventually_near` | [Lean file](../../lib/TopComb/Geometry/AlmostDisjointTrianglesAngles.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles_generalPosition` | [Lean file](../../lib/TopComb/Geometry/AlmostDisjointTrianglesGeneralPosition.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.AlmostDisjointTriangles.exists_generalPosition` | [Lean file](../../lib/TopComb/Geometry/AlmostDisjointTrianglesDensity.lean) | [Audit](../../lib/Audit/Pak.lean) |

## Differences from the paper

The construction uses the base parameter 1/u in place of q, the horizontal offsets 1 + 16uj in place
of p_j/M, and exponents shifted by constants. The estimates use only that adjacent offsets differ by
16u and lie in [1, 2] and that adjacent powers differ by the factor u².

The cases n = 3 and n = 4 are included in the same formal statement.


## Not formalized

- The improvement of the constant 1/12 to (3 − √5)/8 without the angle condition, whose details the
  note omits, and the question on the optimal constant.

## Sources consulted

- I. Pak, Quadratically many almost disjoint triangles in three dimensions, hexagonmath.org
  2612.06757v2 (full text)
