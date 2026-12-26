module

public import TopComb.MetricGraphs.Examples
public import TopComb.MetricGraphs.FreeGroups
public import TopComb.MetricGraphs.PlaneGrids

/-!
# Metric graphs

A *metric graph* is a length space that is glued from segments and points along the ends of the
segments. The combinatorial data are a graph `Γ : Multigraph V E` with the vertices `V` and the
edges `E`, where loops and several edges with the same ends are allowed, and the lengths
`ℓ : E → ℝ≥0` of the edges. `MetricGraph Γ ℓ` is an extended metric space: the distance of points in
different components is `∞`.

## Distances

* `vertexEDist Γ ℓ u v`: the infimum of the lengths of the walks from `u` to `v`.
  `MetricGraph.edist_vertex_vertex`: this is the distance of the vertices in the metric graph. The
  distances of points of edges are given by `MetricGraph.edist_point_vertex`,
  `MetricGraph.edist_point_point` and `MetricGraph.edist_point_point_of_ne`.
* `MetricGraph.metricSpace`: the metric of a connected graph, and `MetricGraph.instIsLengthSpace`.
* `MetricGraph.eVariationOn_point`: the length of an edge as a curve.
* `MetricGraph.isStrictlyIntrinsic`: shortest paths exist if there are finitely many lengths.

## Topology

* `MetricGraph.vertex_injective`, `MetricGraph.isOpenEmbedding_interiors`: there are no additional
  identifications if the lengths at each vertex are bounded below, and never in the interiors.
* `MetricGraph.realizationHomeomorph`, `MetricGraph.quotHomeomorph`: locally finite metric graphs
  have the topology of the topological graph; `MetricGraph.isHomeomorph_ofQuot_iff`: other graphs
  with lengths that are bounded below at each vertex do not.
* `MetricGraph.completeSpace`, `MetricGraph.locallyCompactSpace`,
  `MetricGraph.isCompact_closedEBall`, `MetricGraph.compactSpace_iff`.

## Constructions and characterizations

* `gluedSegmentsIsometryEquiv`: any gluing of segments and points along their ends is a metric
  graph.
* `MetricGraph.lift`, `MetricGraph.map`, `MetricGraph.isometryEquiv`: maps.
* `distGraph`, `isometry_vertex_distGraph`: graphs on the points of a metric space.
* `exists_isometryEquiv_curveGraph`: length spaces that are covered by simple curves are metric
  graphs.
* `MetricGraph.isRealTree_iff`: a metric graph is a real tree if and only if the graph is a tree.

## Cayley graphs

* `CayleySpace S`: the Cayley graph with edges of length `1`. `CayleySpace.dist_vertex_vertex`: its
  vertices carry the word metric. `CayleySpace.isQuasiIsometry_vertex`: the group is
  quasi-isometric to this geodesic space, on which it acts by isometries.
* `isRealTree_cayleySpace_freeGroup`: the Cayley graph of a free group is a tree.
* `exists_isometryEquiv_int`, `exists_isometryEquiv_zmod`, `exists_isometryEquiv_square`,
  `exists_isometryEquiv_triangle`: the line, the circle, and the square and triangular grids.
* `wordLength_int`, `wordLength_zmod`, `wordLength_square`, `wordLength_triangle`: formulas for the
  word metrics.

## Example

Two vertices are joined by two edges of the lengths `1` and `3`. The metric graph is a circle of
length `4`. The vertices have distance `1`, so the edge of length `3` is not a shortest path, but
its length as a curve is `3`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.2.
-/

open Set
open scoped ENNReal NNReal

namespace TopComb.MetricGraphs

/-- The lengths `1` and `3` of two edges. -/
private def twoLengths (b : Bool) : ℝ≥0 := if b then 3 else 1

/-- The distance of the two vertices is the length of the shorter edge. -/
example : edist (MetricGraph.vertex (parallelGraph Bool) twoLengths false)
    (MetricGraph.vertex (parallelGraph Bool) twoLengths true) = 1 := by
  rw [MetricGraph.edist_vertex_vertex, vertexEDist_parallelGraph, iInf_bool_eq]
  simp [twoLengths]

/-- The length of the longer edge as a curve. -/
example : eVariationOn (MetricGraph.point (parallelGraph Bool) twoLengths true) (Icc 0 3) = 3 :=
  MetricGraph.eVariationOn_point (Γ := parallelGraph Bool) (ℓ := twoLengths) true

/-- The metric graph is compact. -/
example : CompactSpace (MetricGraph (parallelGraph Bool) twoLengths) := inferInstance

end TopComb.MetricGraphs
