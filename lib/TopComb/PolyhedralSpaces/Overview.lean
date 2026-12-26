module

public import TopComb.PolyhedralSpaces.FlatTori
public import TopComb.PolyhedralSpaces.InfiniteCube
public import TopComb.PolyhedralSpaces.SimplicialMetrics
public import TopComb.PolyhedralSpaces.Surfaces

/-!
# Polyhedral spaces

A *polyhedral space* is glued from convex polyhedra in Euclidean spaces, spheres or hyperbolic
spaces such that the intersection of two polyhedra is empty or a common face, and such that the
metrics agree on the intersections. It carries the largest semi-metric that is bounded by the
metrics of the polyhedra.

## The data

* `CellAtlas P D A`: a set `P`, shapes `D t ⊆ X t` in metric spaces, and for each shape the set `A
  t` of the cells of this shape, with injective charts `D t → P`. The number of the cells is
  arbitrary.
* `CellAtlas.IsGlued C`: the given (extended, semi-)metric of `P` is the glued one. The space
  `C.Space` always has this metric. `CellAtlas.IsGlued.edist_lt_iff`: distances are given by the
  lengths of strings, `CellAtlas.Joined n x y L`.
* `polyhedron H`, `IsFace H F`: the polyhedron of a set `H` of half-spaces
  `{q | dist q a ≤ dist q b}`, and its faces. The same formula is valid in all model spaces.
* `IsModelSpace κ X`: Euclidean spaces, spheres and hyperbolic spaces of curvature `κ`.
* `CellAtlas.IsPolyhedral C κ H`: a polyhedral space of curvature `κ`.
* `CellAtlas.IsSimplicial`: the same for Euclidean simplices. `edgeAtlas`: the space of an abstract
  simplicial complex with given lengths of the edges.

## The metric

For finitely many isometry types of polyhedra, `[Finite T]`, and any number of cells:

* `CellAtlas.IsPolyhedral.eq_of_edist_eq_zero`: the glued semi-metric is a metric.
* `CellAtlas.IsPolyhedral.completeSpace`: the space is complete.
* `CellAtlas.IsPolyhedral.isStrictlyIntrinsic`, `CellAtlas.IsPolyhedral.isGeodesicSpace`: points at
  finite distance are joined by shortest paths.
* `CellAtlas.IsPolyhedral.locallyFinite_iff`: locally finite spaces.

## Links

* `CellAtlas.Link C K x`: the directions at `x` in all cells, with the metric glued from the angles.
  It is a space glued from polyhedral sets in unit spheres by the atlas `CellAtlas.linkAtlas`.
* `CellAtlas.IsConeRadius`, `CellAtlas.IsConeRadius.ballEquiv`,
  `CellAtlas.IsPolyhedral.exists_ballEquiv`: small balls are balls in the cone over the link.
* `CellAtlas.IsPolyhedral.exists_ballEquiv_metricGraph`: in dimension two the link is a metric
  graph.

## Examples

* `isGlued_gridAtlas`: the flat torus.
* `infiniteCube.exists_isPolyhedral`: a polyhedral space of infinite dimension.

The example at the end obtains shortest paths in the flat torus from its polyhedral structure.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.2.1, 3.6.
* M. R. Bridson, *Geodesics and curvature in metric simplicial complexes*, in: Group Theory from a
  Geometrical Viewpoint, World Scientific, 1991, 373–463.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.7.
-/

open TopComb.LengthStructures TopComb.MetricGluing

namespace TopComb.PolyhedralSpaces

example : IsStrictlyIntrinsic (FlatTorus (Fin 2)) := by
  obtain ⟨H, hH⟩ := exists_isPolyhedral_gridAtlas (ι := Fin 2)
  exact hH.isStrictlyIntrinsic isGlued_gridAtlas

end TopComb.PolyhedralSpaces
