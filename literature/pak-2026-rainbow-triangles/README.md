# Monochromatic or rainbow triangles in three dimensions

Igor Pak, *Monochromatic or rainbow triangles in three dimensions*, research note,
hexagon:2611.01120v1 (2026).

Source: https://hexagonmath.org/pdf/2611.01120v1 — https://hexagonmath.org/pdf/2611.01120v1

Formalized in this collection; the authors of the paper were not involved.

For every coloring of three-dimensional space with an arbitrary set of colors and every
nondegenerate triangle, some congruent copy of the triangle has all vertices of one color or of
three different colors. The note proves this with an odd closed sequence of triangles on three
concentric circles and with sequences of equal chords on a sphere. Earlier results gave this in
three dimensions for acute and right triangles. Theorem 1.1 with its proof in Section 4, and Lemmas
2.1 and 3.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.RamseyTriangle.congruent_monochromatic_or_rainbow` | proved | For every map from three-space to any type of colors and every noncollinear triple of points there are three points with the same three distances whose colors are all equal or pairwise distinct. |
| Theorem 1.1, side lengths | `TopComb.RamseyTriangle.monochromatic_or_rainbow` | proved | The same for three positive lengths that satisfy the strict triangle inequalities. |
| Lemma 2.1 | `TopComb.RamseyTriangle.exists_odd_closed_walk` | proved | There is ε with 0 < ε < min{a, b, c} such that for any points A, B at distance ε and any point X at the same distance a, b or c from A and B, an odd closed sequence starting at X has every step forming triangles congruent to the given one with A and with B. |
| Lemma 2.1, choice of radii and angles | `TopComb.RamseyTriangle.exists_steps` | proved | Radii of three concentric circles and step angles for which an odd number of rounds closes up. |
| Lemma 3.1 | `TopComb.RamseyTriangle.exists_equal_chord_walk` | proved | For 0 < h < s any two points of a sphere of radius s are joined on the sphere by finitely many chords of length h. |
| Section 4, Step 2 | `TopComb.RamseyTriangle.propagate_sphere` | proved | A property of points of a sphere of radius s that passes along chords of length h < s holds on the whole sphere once it holds at one point. |
| Section 4, Step 3 | `TopComb.RamseyTriangle.propagate_space` | proved | A property of points of three-space that passes along steps of a fixed positive length holds everywhere once it holds at one point. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RamseyTriangle.congruent_monochromatic_or_rainbow` | [Lean file](../../lib/TopComb/Geometry/RamseyTriangles.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.RamseyTriangle.monochromatic_or_rainbow` | [Lean file](../../lib/TopComb/Geometry/RamseyTriangles.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.RamseyTriangle.exists_odd_closed_walk` | [Lean file](../../lib/TopComb/Geometry/RamseyTriangles.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.RamseyTriangle.exists_steps` | [Lean file](../../lib/TopComb/Geometry/RamseyTriangleAngles.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.RamseyTriangle.exists_equal_chord_walk` | [Lean file](../../lib/TopComb/Geometry/RamseyTriangles.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.RamseyTriangle.propagate_sphere` | [Lean file](../../lib/TopComb/Geometry/RamseyTriangleSphere.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.RamseyTriangle.propagate_space` | [Lean file](../../lib/TopComb/Geometry/RamseyTriangleSphere.lean) | [Audit](../../lib/Audit/Pak.lean) |

## Differences from the paper

Lemma 2.1 is proved without inequality (2.2). The first step angle may be taken with either sign,
and one of the two resulting sums of angles is not constant near zero, which suffices for the
intermediate value theorem.

Lemma 3.1 and the propagation steps use the connectedness of the sphere and of space: two points at
distance less than h have a common point at distance h. The note joins points along a subdivided
great circle.


## Not formalized

- The discussion of earlier results in Section 1.2.

## Sources consulted

- I. Pak, Monochromatic or rainbow triangles in three dimensions, hexagonmath.org 2611.01120v1 (full
  text)
