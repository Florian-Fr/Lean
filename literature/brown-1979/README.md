# Voronoi diagrams from convex hulls

Kevin Q. Brown, *Voronoi diagrams from convex hulls*, Information Processing Letters 9(5), 223–228
(1979).

Source: doi:10.1016/0020-0190(79)90074-7 — https://doi.org/10.1016/0020-0190(79)90074-7

Formalized in this collection; the authors of the paper were not involved.

The nearest-point and the farthest-point Voronoi diagram of N points in the plane or in K-space are
obtained from the convex hull of N points in one dimension more, the images of the points under an
inversion. In the plane this gives an algorithm with O(N log N) steps. The correspondence between
the points of the two Voronoi diagrams and the supporting hyperplanes of the convex hull of the
inverted points, in every dimension; not the algorithm.

Formalization: lib/TopComb/Arrangement.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Sections 5 and 7, nearest-point diagram | `TopComb.nearestSites_iff_exists_supporting` | proved | The sites lie in a hyperplane H and the centre c of the inversion does not. A nonempty set T of sites is the set of all nearest sites of some point of H if and only if there is a hyperplane that does not contain c, has the hull of the inverted sites on the same closed side as c, and contains exactly the images of T. |
| Sections 5 and 7, farthest-point diagram | `TopComb.farthestSites_iff_exists_supporting` | proved | The same for the farthest sites and the hyperplanes that separate the hull from c. |
| Section 5, nearest sites and faces | `TopComb.isExposed_convexHull_inversion_nearest` | proved | The images of the nearest sites of a point are the inverted sites on an exposed face of the hull. |
| Section 5, farthest sites and faces | `TopComb.isExposed_convexHull_inversion_farthest` | proved | The images of the farthest sites of a point are the inverted sites on an exposed face of the hull. |
| Section 5, Voronoi points and planes | `TopComb.existsUnique_center_iff_existsUnique_normal` | proved | A set of sites has exactly one equidistant point in H if and only if the images lie on exactly one hyperplane that avoids c. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.nearestSites_iff_exists_supporting` | [Lean file](../../lib/TopComb/Arrangement/VoronoiInversion.lean) | [Audit](../../lib/Audit/VoronoiInversion.lean) |
| `TopComb.farthestSites_iff_exists_supporting` | [Lean file](../../lib/TopComb/Arrangement/VoronoiInversion.lean) | [Audit](../../lib/Audit/VoronoiInversion.lean) |
| `TopComb.isExposed_convexHull_inversion_nearest` | [Lean file](../../lib/TopComb/Arrangement/VoronoiInversion.lean) | [Audit](../../lib/Audit/VoronoiInversion.lean) |
| `TopComb.isExposed_convexHull_inversion_farthest` | [Lean file](../../lib/TopComb/Arrangement/VoronoiInversion.lean) | [Audit](../../lib/Audit/VoronoiInversion.lean) |
| `TopComb.existsUnique_center_iff_existsUnique_normal` | [Lean file](../../lib/TopComb/Arrangement/VoronoiInversion.lean) | [Audit](../../lib/Audit/VoronoiInversion.lean) |

## Differences from the paper

Stated for sites in a hyperplane of a real inner product space of any dimension.

Steps 4 and 5 of Section 5 assign a Voronoi point to every face of the hull. Lean considers the
faces whose plane does not contain the centre of the inversion. A face whose plane contains the
centre comes from sites on a line: for the sites (0,0), (1,0), (2,0), (0,1) the images of the first
three span such a face, and the three sites have no equidistant point.


## Not formalized

- The connection rules of Step 6 in Section 5 and of Section 7: which Voronoi points are joined by a
  segment or lie on a common ray or face.
- The algorithm and its running time, and the remarks on expected time in Section 6.

## Sources consulted

- Information Processing Letters 9, no. 5 (16 December 1979), 223–228 (the printed paper; read in
  full)
