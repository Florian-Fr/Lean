module

public import TopComb.MetricCones.ConesOverPaths
public import TopComb.MetricCones.EuclideanProducts
public import TopComb.MetricCones.ProjectiveCone
public import TopComb.MetricCones.SpaceForms

/-!
# Products and cones of metric spaces: overview

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 3.6 and
Example 10.2.2.

## Products

* The direct product is `WithLp 2 (X × Y)`. `isLengthSpace_withLp`,
  `SplittingTheorem.isGeodesicSpace_prod`: products of length spaces and of geodesic spaces.
* `NormProd N X Y`: the product with respect to a norm `N` of the plane that is monotone on the
  nonnegative vectors, with the same properties. `isMonotone_of_triangle`: monotony is necessary.
* `isGeodesicSegment_prod_iff`, `exists_isGeodesicWithSpeed_prod_iff`: shortest paths and geodesics
  in the direct product.
* `IsMetricallyConvex`, `IsLocallyMetricallyConvex`: convex and locally convex subsets.
* `exists_rectangle_equiv`: the product of two shortest paths is a rectangle.

## Cones

`KCone κ X` is the **cone of curvature `κ`** over a space `X` whose distances may be infinite. Its
points have the polar coordinates `(r, x)`, `KCone.mk κ r x`, with `0 ≤ r` and `√κ * r ≤ π`; the
distance of `(r, x)` and `(s, y)` is the third side of the triangle in the plane of curvature `κ`
with the sides `r`, `s` and the angle `min (d(x, y)) π` (`KCone.dist_mk_mk`, `sideDist`). The case
`κ = 0` is the Euclidean cone (`KCone.dist_mk_mk_sq`), `κ = 1` the spherical suspension
(`KCone.cos_dist_mk_mk`) and `κ = -1` the hyperbolic cone (`KCone.cosh_dist_mk_mk`).

* The metric: `sideDist_triangle`, instance `MetricSpace (KCone κ X)`. Characterization by
  comparison angles: `KCone.compAngle_mk_mk`.
* Topology: `KCone.isOpenEmbedding_mk`, `KCone.isQuotientMap_mk`, `KCone.completeSpace_iff`,
  `KCone.properSpace_iff`.
* **Length spaces**: `KCone.isLengthSpace_iff`, `KCone.isGeodesicSpace_iff`.
* Shortest paths: `KCone.eq_ray`, `KCone.exists_apply_eq_apex_iff`, `KCone.exists_projection`,
  `KCone.exists_eqOn_overPath`, `KCone.exists_isometry_planarSector`.
* The angle at the apex: `KCone.hasAngle_ray`.
* Scaling: `KCone.scaleEquiv`, `KCone.homothetyEquiv`, `KCone.isScaleInvariant_apex`,
  `KCone.reflection`.
* Cones over spheres: `KCone.euclideanEquiv`, `KCone.sphereEquiv`, `KCone.hyperbolicEquiv`,
  `KCone.scaledSphereEquiv`, `KCone.scaledHyperbolicEquiv`, `KCone.nonempty_suspension_sphere`,
  `KCone.isCATSpace_and_isCBBSpace_angSphere`.
* Other examples: `KCone.exists_planarSector_equiv`, `KCone.projectiveEquiv`.
* Recognition of a cone in a given metric space: `KCone.IsPolarMap`, `KCone.equivOfPolar`.

## Example

In the Euclidean cone over the segment `[0, 3π/2]` the points with radius `1` over the ends have
distance `2`: the shortest path goes through the apex. In the plane the corresponding points of the
sector have distance `√2`.
-/

public section

open Real Set

namespace TopComb.MetricCones

/-- In the cone over `[0, 3π/2]` the points at distance `1` from the apex over the ends of the
segment have distance `2`. -/
theorem KCone.dist_ends_eq_two (h₀ : (0 : ℝ) ∈ Icc 0 (3 * π / 2))
    (h₁ : 3 * π / 2 ∈ Icc 0 (3 * π / 2)) :
    dist (KCone.mk 0 1 (⟨0, h₀⟩ : Icc 0 (3 * π / 2))) (KCone.mk 0 1 ⟨3 * π / 2, h₁⟩) = 2 := by
  rw [(KCone.dist_eq_radius_add_radius_iff one_pos one_pos (by simp [pi_pos.le])).2]
  · norm_num
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg h₁.1]
    exact ENNReal.ofReal_le_ofReal (by linarith [pi_pos])

/-- The corresponding points of the planar sector have distance `√2`. -/
theorem KCone.dist_planar_ends : dist (1 : ℂ) (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = √2 := by
  have h := norm_polar_sub_sq 1 1 0 (3 * π / 2)
  have h1 : cos |0 - 3 * π / 2| = 0 := by
    rw [cos_abs, cos_eq_zero_iff]
    exact ⟨-2, by push_cast; ring⟩
  rw [h1] at h
  rw [← sqrt_sq (dist_nonneg (x := (1 : ℂ))), dist_eq_norm]
  norm_num at h ⊢
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact congrArg _ h

end TopComb.MetricCones
