module

public import TopComb.Subdivisions.ConvexPolygon
public import TopComb.Subdivisions.Lawson
public import TopComb.Subdivisions.LodayCoordinates
public import TopComb.Subdivisions.PointsOnLine
public import TopComb.Subdivisions.TamariTopology

/-!
# Triangulations of point configurations: an overview

A point configuration is a finite family of points `a : ι → E` in a real vector space of finite
dimension. The cells of a subdivision are sets of labels, so labels that no cell uses are allowed.
This module imports the main results. The number of points is `n`, and `d` is the dimension of `E`.
In the results on the secondary polytope and in the theorems on the connection of triangulations by
flips it is assumed that the points span `E` affinely.

## Subdivisions

* `TopComb.Subdivisions.Subdivision`: the polyhedral subdivisions of a point configuration, ordered
  by refinement. `TopComb.Subdivisions.Subdivision.isMin_iff`: the triangulations are the minimal
  subdivisions.
* `TopComb.Subdivisions.regularSubdivision`: the subdivision by the lower hull of lifted points.
  `TopComb.Subdivisions.dense_isTriangulation`: for a dense set of heights it is a triangulation.
* `TopComb.Subdivisions.exists_isTriangulation_le_regularSubdivision`: a regular subdivision has a
  refinement to a regular triangulation;
  `TopComb.Subdivisions.Subdivision.exists_isTriangulation_le`: every subdivision has a refinement
  to a triangulation.
* `TopComb.Subdivisions.mem_delaunaySubdivision_iff`: for the squares of the norms as heights the
  cells are given by the spheres with no point inside (the Delaunay subdivision).

## The secondary polytope

* `TopComb.Subdivisions.secondaryFaceOrderIso`: **the theorem of Gelfand, Kapranov and Zelevinsky**,
  the nonempty faces of the secondary polytope are the regular subdivisions.
  `TopComb.Subdivisions.extremePoints_secondaryPolytope`: the vertices are the vectors of the
  regular triangulations; `TopComb.Subdivisions.affineDim_secondaryPolytope`: the dimension is
  `n - d - 1`.
* `TopComb.Subdivisions.secondaryPolygonOrderIso`: the secondary polytope of a convex polygon is an
  associahedron; `TopComb.Subdivisions.secondaryLineOrderIso`: the secondary polytope of points on a
  line is a cube.

## Flips

* `TopComb.Subdivisions.isTriangulation_iff_of_circuit`: **a circuit has exactly two
  triangulations**. `TopComb.Subdivisions.Subdivision.IsFlip`: two triangulations that are the only
  triangulations that refine a subdivision with one circuit.
* `TopComb.Subdivisions.isFlip_of_adj`: the edges of the secondary polytope are flips;
  `TopComb.Subdivisions.reflTransGen_isFlip`: **the regular triangulations are connected by flips**;
  `TopComb.Subdivisions.card_isFlip_ge`: a regular triangulation has at least `n - d - 1` flips.
* `TopComb.Subdivisions.reflTransGen_isFlip_planar`: **the theorem of Lawson**, all triangulations
  of a configuration of different points in the plane are connected by flips.

## The Tamari lattice

* `TopComb.Subdivisions.bracketOrderIso`: **the theorem of Huang and Tamari**, the Tamari order on
  the triangulations of a convex polygon is the componentwise order of the bracket vectors. In
  particular it is a lattice.
* `TopComb.Subdivisions.triangulationEquiv_apply`: the coordinates of Loday for the vertices of the
  associahedron; `TopComb.Subdivisions.le_iff_reflTransGen_lt`: the Tamari order is given by the
  edges of the associahedron, oriented by a linear functional.
* `TopComb.Subdivisions.contractible_or_sphere_tamari`: **the theorem of Björner and Wachs**, a
  nonempty open interval is contractible or a sphere up to homotopy;
  `TopComb.Subdivisions.mu_tamari`: the values of the Möbius function are `0`, `1` and `-1`;
  `TopComb.Subdivisions.mu_bot_top_tamari`: the value for the whole lattice.

## Examples

The end of this file has the numbers for a pentagon with vertices on a parabola.
-/

@[expose] public section

open IncidenceAlgebra MeasureTheory Module Set

namespace TopComb.Subdivisions

/-- The secondary polytope of the pentagon with the vertices `(i, i ^ 2)` is a polygon, and its
faces are those of the associahedron. -/
example : Convex.affineDim (secondaryPolytope (volume : Measure Plane)
      fun i : Fin (3 + 2) => (!₂[(i : ℝ), (i : ℝ) ^ 2] : Plane)) = 2 ∧
    Nonempty ({F // F ∈ PaperLib.polytopeFaces (secondaryPolytope (volume : Measure Plane)
        fun i : Fin (3 + 2) => (!₂[(i : ℝ), (i : ℝ) ^ 2] : Plane))} ≃o
      {F // F ∈ PaperLib.polytopeFaces (TopComb.Polytopes.associahedron 3)}) := by
  have ha := isConvexPolygon_parabola 3
  refine ⟨?_, ⟨secondaryPolygonOrderIso volume ha (by norm_num)⟩⟩
  have h := affineDim_secondaryPolytope volume (ha.affineSpan_eq_top (by norm_num))
  have h2 : finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [h2, Fintype.card_fin] at h
  omega

/-- Any two triangulations of the pentagon are connected by flips. -/
example {T T' : Subdivision fun i : Fin (3 + 2) => (!₂[(i : ℝ), (i : ℝ) ^ 2] : Plane)}
    (hT : T.IsTriangulation) (hT' : T'.IsTriangulation) :
    Relation.ReflTransGen Subdivision.IsFlip T T' :=
  have ha := isConvexPolygon_parabola 3
  reflTransGen_isFlip_planar finrank_euclideanSpace_fin (ha.injective (by norm_num))
    (ha.affineSpan_eq_top (by norm_num)) hT hT'

/-- The five triangulations of a pentagon form a cycle of length five in the Tamari lattice, so that
the interval between the least and the greatest one is a sphere of dimension `0`. -/
example [LocallyFiniteOrder (TopComb.Polytopes.Triangulation 3)]
    [DecidableEq (TopComb.Polytopes.Triangulation 3)] :
    mu ℤ (⊥ : TopComb.Polytopes.Triangulation 3) ⊤ = 1 := by
  rw [mu_bot_top_tamari]
  norm_num

end TopComb.Subdivisions
