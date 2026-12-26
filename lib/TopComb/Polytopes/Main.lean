module

public import TopComb.Polytopes.BlindMani
public import TopComb.Polytopes.MonotonePaths
public import TopComb.Polytopes.OrderedPartitions
public import TopComb.Polytopes.PermutohedronZonotope
public import TopComb.Polytopes.Tamari

/-!
# The combinatorics of convex polytopes: an overview

A polytope is the convex hull of a finite set (`Convex.IsPolytope`), its faces are the exposed faces
(`Convex.IsFace`), and its dimension is `Convex.affineDim`. This module imports the main results.

## The graph of a polytope

* `TopComb.Polytopes.exists_adj_lt`: a vertex that does not maximize a linear functional has a
  neighbor with a larger value. `TopComb.Polytopes.connected_graph`: the graph is connected.
* `TopComb.Polytopes.isVertexConnected_graph`: **Balinski's theorem**, the graph of a polytope of
  dimension `d` is `d`-connected.
* `TopComb.Polytopes.exists_orderIso_of_graph_iso`: **the theorem of Blind and Mani**, with the proof of
  Kalai: the graph of a simple polytope determines its face lattice.

## The face lattice

* `TopComb.Polytopes.FaceLattice P` is a complete lattice, graded by the dimension
  (`TopComb.Polytopes.grade_faceLattice`), with the diamond property
  (`TopComb.Polytopes.isThinPoset_faceLattice`) and Eulerian
  (`TopComb.Polytopes.isEulerianPoset_faceLattice`).
* `TopComb.Polytopes.exists_interval`: every interval is the face lattice of a polytope;
  `TopComb.Polytopes.exists_dual`: the opposite of the face lattice is the face lattice of a polytope.
* `TopComb.Polytopes.nonempty_homeomorph_sphere_Ioo`: the open intervals are spheres.

## Permutohedra, zonotopes, associahedra

* `TopComb.Polytopes.orderedPartitionFaceOrderIso`: the nonempty faces of the permutohedron are the
  ordered partitions; `TopComb.Polytopes.ncard_extremePoints_permutohedron`: it has `n!` vertices;
  `TopComb.Polytopes.coxeterFaceOrderIso`: its boundary is dual to the Coxeter complex of the symmetric
  group.
* `TopComb.Polytopes.zonotopeFaceEquiv`: the nonempty faces of a zonotope are the faces of a central
  hyperplane arrangement, with the opposite order;
  `TopComb.Polytopes.permutohedron_eq_image_zonotope`: the permutohedron is a zonotope.
* `TopComb.Polytopes.IsBuildingSet.nonempty_homeomorph_sphere_nestedSetComplex`: for a building set
  on `d + 2` elements that contains the whole set, the nested set complex is a sphere of dimension
  `d`. Its faces are the nested sets that index the proper faces of the nestohedron, a polytope of
  dimension `d + 1` (`TopComb.Polytopes.IsBuildingSet.tightSystem`), with the opposite order.
* `TopComb.Polytopes.nonempty_homeomorph_sphere_dissectionComplex`: **the complex of the dissections of a
  convex polygon is a sphere**; `TopComb.Polytopes.associahedronFaceOrderIso`: the nonempty faces of the
  associahedron are the dissections; `TopComb.Polytopes.ncard_extremePoints_associahedron`: the number of
  the vertices is a Catalan number; `TopComb.Polytopes.graph_associahedron_adj_iff`: the edges are the
  flips of triangulations, and these generate the Tamari order.

## Cellular strings

* `TopComb.Polytopes.nonempty_homotopyEquiv_sphere_cellularString`: **the theorem of Billera, Kapranov
  and Sturmfels**: the proper cellular strings on a polytope of dimension `d + 2`, with respect to a
  linear functional that is not constant on any edge, form a poset that is homotopy equivalent to the
  sphere of dimension `d`.
* `TopComb.Polytopes.isMin_cellularString_iff`: the minimal strings are the monotone paths.

## Examples

The end of this file has the numbers for the hexagon and the pentagon: the permutohedron of
`{0, 1, 2}` and the associahedron of the triangulations of a pentagon.
-/

@[expose] public section

open Convex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Polytopes

/-- The permutohedron of `{0, 1, 2}` is a hexagon. -/
example : affineDim (permutohedron 3) = 2 ∧ ((permutohedron 3).extremePoints ℝ).ncard = 6 :=
  ⟨affineDim_permutohedron 3, ncard_extremePoints_permutohedron 3⟩

/-- The ordered partition `({0, 1}, {2})` gives an edge of the hexagon. -/
example : affineDim (orderedPartitionFaceOrderIso 3
    (.ofMap fun i => ((![0, 0, 1] : Fin 3 → Fin 2) i : ℕ))).1 = 1 := by
  have h := affineDim_orderedPartitionFace (n := 3) (k := 1) ![0, 0, 1] (by decide)
  omega

/-- The associahedron of the triangulations of a pentagon is a pentagon. -/
example : affineDim (associahedron 3) = 2 ∧ ((associahedron 3).extremePoints ℝ).ncard = 5 :=
  ⟨affineDim_associahedron (by omega), by
    rw [ncard_extremePoints_associahedron (by omega), catalan_three]⟩

/-- The dissections of a hexagon form a sphere of dimension two. -/
example : Nonempty ((dissectionComplex 6).Realization ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_homeomorph_sphere_dissectionComplex 2

/-- A polygon has two monotone paths, up to homotopy: its proper cellular strings form a sphere of
dimension zero. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
    {f : E →ₗ[ℝ] ℝ} (hP : IsPolytope P) (hf : IsGeneric P f) (hd : affineDim P = 2) :
    Nonempty ((orderComplex (ProperCellularString hP hf)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  nonempty_homotopyEquiv_sphere_cellularString hP hf (d := 0) hd

end TopComb.Polytopes
