module

public import TopComb.PolyhedralSpheres.BallComplexes
public import TopComb.PolyhedralSpheres.CollapsibleSpheres
public import TopComb.PolyhedralSpheres.LowDimensions
public import TopComb.PolyhedralSpheres.Subdivisions
public import TopComb.PolyhedralSpheres.SurfaceCollapses
public import TopComb.PolyhedralSpheres.VertexLinks

/-!
# Polyhedral complexes, ball complexes and triangulated spheres

Statements from Sections 11 and 12 of A. Björner, *Topological methods*, Handbook of Combinatorics,
Elsevier, 1995.

* `TopComb.GeometricPolyhedralComplex.IsSubdivision`: subdivisions of polyhedral complexes.
  `exists_isSubdivision_vertices_eq` is the simplicial subdivision without new vertices, and
  `pulledSubdivision` is the general construction, which contains the barycentric subdivision.
* `TopComb.CW.exists_isRegularCW_closedCells_eq_iff`: a finite family of balls in a Hausdorff space
  is the family of the closed cells of a regular CW complex if and only if the interiors partition
  the space and the boundary of each ball is a union of members of the family.
* `TopComb.LocalHomology.nonempty_link_homotopyEquiv_sphere`: in a triangulated manifold of
  dimension `d` the links of the vertices are homotopy equivalent to the sphere of dimension
  `d - 1`.
* `TopComb.isCombinatorialSphere_of_collapsible_deletion`: a closed combinatorial manifold that is
  collapsible after the removal of a facet is a combinatorial sphere.
* `TopComb.isCombinatorialSphere_of_homeomorph_sphere_of_le_two`: triangulated spheres of dimension
  at most two are combinatorial spheres.
* `TopComb.isCombinatorialManifold_of_chartedSpace`: triangulated manifolds of dimension at most
  three are combinatorial manifolds. `isCombinatorialSphere_link_of_chartedSpace` is the statement
  for the links.
-/
