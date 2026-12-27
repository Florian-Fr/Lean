module

public import TopComb.ConvexSurfaceArea.BoundaryCurve
public import TopComb.ConvexSurfaceArea.Continuity
public import TopComb.ConvexSurfaceArea.Simplex

/-!
# Perimeter and surface area of convex bodies: overview

For a set `C` in a Euclidean space `E` of dimension `d`, `surfaceArea C` is the
`(d - 1)`-dimensional Hausdorff measure `μHE[d - 1]` of the frontier of `C`, with values in
`[0, ∞]` and with the normalization in which a unit cube of dimension `d - 1` has measure one. In
the plane it is the perimeter, the length of the boundary curve (`surfaceArea_eq_eVariationOn`).

* `surfaceArea_mono`: a convex set contained in a bounded set has at most the same surface area.
* `surfaceArea_ne_top`, `toReal_surfaceArea_pos`: it is finite for bounded convex sets and positive
  for bounded sets with an interior point.
* `surfaceArea_homothety_image`, `surfaceArea_vadd`, `surfaceArea_image_isometryEquiv`: homotheties,
  translations and isometries.
* `continuousOn_toReal_surfaceArea_convexBody`: it is a continuous real function, for the
  Hausdorff distance, of a convex body with an interior point. `tendsto_toReal_surfaceArea` is the
  statement for sequences and filters of sets, and `mul_surfaceArea_le_of_hausdorffDist_le`,
  `surfaceArea_le_mul_of_hausdorffDist_le` give explicit bounds.
* `surfaceArea_closedBall`, `toReal_surfaceArea_closedInterior`,
  `toReal_surfaceArea_convexHull_triangle`: balls, simplices and triangles.

## Example

The perimeter of the triangle with the vertices `(0, 0)`, `(3, 0)`, `(0, 4)` is `12`.
-/

@[expose] public section

open Module Set

namespace TopComb.ConvexSurfaceArea

/-- The right triangle with legs `3` and `4` has perimeter `12`. -/
example : (surfaceArea (convexHull ℝ
    {!₂[(0 : ℝ), 0], !₂[(3 : ℝ), 0], !₂[(0 : ℝ), 4]})).toReal = 12 := by
  rw [toReal_surfaceArea_convexHull_triangle finrank_euclideanSpace_fin]
  · have h1 : √(3 ^ 2 + 4 ^ 2 : ℝ) = 5 := by
      rw [show (3 ^ 2 + 4 ^ 2 : ℝ) = 5 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    simp [EuclideanSpace.dist_eq, Real.dist_eq, h1]
    norm_num
  · rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (mem_insert _ _)]
    rintro ⟨v, hv⟩
    obtain ⟨s, hs⟩ := hv !₂[(3 : ℝ), 0] (by simp)
    obtain ⟨t, ht⟩ := hv !₂[(0 : ℝ), 4] (by simp)
    have h1 : 3 = s * v 0 := by simpa using congrArg (· 0) hs
    have h2 : s = 0 ∨ v 1 = 0 := by simpa using congrArg (· 1) hs
    have h3 : 4 = t * v 1 := by simpa using congrArg (· 1) ht
    rcases h2 with h2 | h2
    · norm_num [h2] at h1
    · norm_num [h2] at h3

end TopComb.ConvexSurfaceArea
