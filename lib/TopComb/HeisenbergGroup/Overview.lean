module

public import TopComb.HeisenbergGroup.Cones
public import TopComb.HeisenbergGroup.Dimension
public import TopComb.HeisenbergGroup.Gauge
public import TopComb.HeisenbergGroup.Holonomy

/-!
# The Heisenberg group with its Carnot–Carathéodory distance: overview

This module imports the geometry of the Heisenberg group. The source is D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Section 5.4.3.

The group is `ℝ³` with the product `(x, y, z) (x', y', z') = (x + x', y + y', z + z' + x y')`. The
type `Heis` carries the Carnot–Carathéodory distance of the left invariant fields `(1, 0, 0)` and
`(0, 1, x)` (`leftFields`), and `TauCeti.Nil` carries the left invariant Riemannian metric
`dx² + dy² + (dz - x dy)²`. Besides `coords p = (x, y, z)` the coordinates `planar p = x + i y` and
`height p = z - x y / 2` are used, in which the inverse is `(w, h) ↦ (-w, -h)`.

## The distance

* `Heis.edist_eq_controlDistance`, `Heis.coordsHomeomorph`: the distance is finite and induces the
  topology of `ℝ³`; `Heis.instIsIsometricSMul`: left translations are isometries.
* `Heis.dilation`, `Heis.dist_dilation`: the dilations `(t x, t y, t² z)`.
* `Heis.gauge_le_dist`, `Heis.dist_le_gauge`: the distance and the gauge `max(|w|, √|h|)`;
  `Heis.box_subset_closedBall_subset_box`: balls and boxes.

## Shortest paths

* `length_ge_arc`, `eq_arc_of_hasUnitSpeedOn`: the problem of Dido, from the isoperimetric
  inequality.
* `Heis.isShortestPath_iff`: the shortest paths are the lifts of segments and of circular arcs of at
  most one full circle. `Heis.eqOn_of_planar_ne`, `Heis.exists_geodesic_vertical`: uniqueness, and
  the points that are joined by infinitely many shortest paths.
* `Heis.dist_one_eq_mul`, `Heis.dist_one_eq_mul_div_sin`: the formula for the distance.

## Large and small scales

* `Heis.dimH_eq_four`: the Hausdorff dimension is `4`.
* `Heis.abs_riemannianDist_sub_dist_le`: the Riemannian distance differs by at most `4π`.
* `Heis.isTangentCone_heis`, `Heis.isAsymptoticCone_nil`: tangent cone and asymptotic cone.

## Holonomy

* `holonomy`, `holonomyGroup`, `curvature`: connections with a line as fibre over a normed space;
  `transport_eq_integral_curvature`: the holonomy of a simple closed plane curve.

## Example

On the vertical axis the distance of `(0, 0, 0)` and `(0, 0, z)` is `2 √(π |z|)`, the length of a
circle that encloses the area `|z|`. So the vertical axis has no piece of finite length, and the
point `(0, 0, z)` is joined to `(0, 0, 0)` by one shortest path for every initial direction.
-/

public section

open Set TauCeti
open scoped Real ENNReal

namespace TopComb.HeisenbergGroup

/-- The distance of two points of a vertical line. -/
theorem dist_vertical (x y z z' : ℝ) :
    dist (Heis.coords.symm (x, y, z)) (Heis.coords.symm (x, y, z')) = 2 * √(π * |z' - z|) := by
  have h1 : Heis.planar ((Heis.coords.symm (x, y, z))⁻¹ * Heis.coords.symm (x, y, z')) = 0 := by
    rw [Heis.planar_inv_mul]
    simp [Heis.planar]
  have h2 : Heis.height ((Heis.coords.symm (x, y, z))⁻¹ * Heis.coords.symm (x, y, z')) =
      z' - z := by
    rw [Heis.height_inv_mul]
    simp [Heis.planar, Heis.height]
    ring
  rw [Heis.dist_eq_dist_one, Heis.dist_one_eq_of_planar_eq_zero h1, h2]

/-- For every initial direction there is a shortest path from `(0, 0, 0)` to `(0, 0, 1)`; its
length is `2 √π`, and its projection is a circle that encloses the area `1`. -/
example : ∃ k : ℝ, k ≠ 0 ∧ |k| = √(π / |1|) ∧ ∀ u : ℂ, ‖u‖ = 1 →
    |k| * dist 1 (Heis.mk 0 1) ≤ 2 * π ∧ Heis.geodesic u k (dist 1 (Heis.mk 0 1)) = Heis.mk 0 1 :=
  Heis.exists_geodesic_vertical one_ne_zero

end TopComb.HeisenbergGroup
