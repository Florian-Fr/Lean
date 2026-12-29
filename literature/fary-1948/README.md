# On straight-line representation of planar graphs

István Fáry, *On straight-line representation of planar graphs*, Acta Sci. Math. (Szeged) 11 (1948),
229–233.

Formalized in this collection; the authors of the paper were not involved.

Every finite simple graph that is drawn in the plane has a drawing with straight edges that has the
same regions, with the same edges and vertices in their boundaries and the same unbounded region.
The existence of a drawing with straight edges for every finite simple planar graph; for 3-connected
graphs also with convex regions and a given outer cycle. The correspondence of the regions is not
included.

Formalization: TopComb library; books/lectures-on-polytopes.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, existence of a drawing with straight edges | `LecturesOnPolytopes.exercise_4_7` | proved-weaker | A finite simple graph has a drawing in the plane, with arbitrary arcs as edges, if and only if it has a drawing with straight edges. The printed theorem says in addition that the regions of a given drawing correspond to the regions of the straight drawing. |
| 3-connected graphs, convex regions | `LecturesOnPolytopes.corollary_4_9` | proved | Every finite 3-connected planar graph has a drawing with straight edges in which the bounded regions are the interiors of convex polygons that form a convex polygon. This statement is not in the paper. |
| 3-connected graphs, given outer cycle | `LecturesOnPolytopes.corollary_4_9_outer` | proved | The vertices of the outer polygon can be the vertices of any cycle without chords that does not separate the graph. This statement is not in the paper. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `LecturesOnPolytopes.exercise_4_7` | [Lean file](../../books/lectures-on-polytopes/LecturesOnPolytopes/Lecture4/PlanarDrawings.lean) | [Audit](../../books/lectures-on-polytopes/AuditLecture4PlanarDrawings.lean) |
| `LecturesOnPolytopes.corollary_4_9` | [Lean file](../../books/lectures-on-polytopes/LecturesOnPolytopes/Lecture4/PlanarDrawings.lean) | [Audit](../../books/lectures-on-polytopes/AuditLecture4PlanarDrawings.lean) |
| `LecturesOnPolytopes.corollary_4_9_outer` | [Lean file](../../books/lectures-on-polytopes/LecturesOnPolytopes/Lecture4/PlanarDrawings.lean) | [Audit](../../books/lectures-on-polytopes/AuditLecture4PlanarDrawings.lean) |

## Differences from the paper

In the paper two drawings are equal if their vertices, edges and regions correspond one to one, with
the same incidences, and the unbounded regions correspond to each other. Lean compares only the
graphs.

The proof in Lean uses Steinitz' theorem on the graphs of 3-polytopes and glues drawings along
edges. The proof in the paper adds edges until all regions are triangles, and then uses induction on
the number of vertices.


## Not formalized

- The correspondence between the regions of the given drawing and the regions of the drawing with
  straight edges.
- The lemmas of the paper on drawings in which every region is bounded by three edges.

## Sources consulted

- Acta Sci. Math. (Szeged) 11 (1948), 229–233 (the printed paper, received November 25, 1946; read
  in full)
