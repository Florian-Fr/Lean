module

public import TopComb.ConeCurvature.CircularCones
public import TopComb.ConeCurvature.CirclesAndSegments
public import TopComb.ConeCurvature.ConesOverLines
public import TopComb.ConeCurvature.ConnectedBases
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The curvature of cones: overview

`KCone κ X` is the cone of curvature `κ` over a space `X` whose distances may be infinite
(`TopComb.MetricCones`). The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), Sections 4.1 and 4.7, where `κ = 0`.

## Main results

`AngleSpace X` is `X` with the distances truncated at `π`, the angles at the apex.

* `isCATSpace_kCone_tfae`: the cone has curvature at most `κ`, locally or in the large, if and only
  if the comparison holds near the apex, if and only if the base (each component of the base) has
  curvature at most `1` in the large.
* `isCBBSpace_kCone_tfae`: the cone has curvature at least `κ`, locally or in the large, if and only
  if the base has curvature at least `1` in the large and all triangles have perimeter at most `2π`,
  for the truncated distances.
* `isCBBSpace_kCone_iff_finiteComponent`, `isCBBSpace_kCone_iff_metricSpace`,
  `isCBBSpace_kCone_iff_connected`, `isCBBSpace_kCone_iff_isAlexandrov`: the same in terms of the
  distances of the base. The base may also consist of two points at distance more than `π`.
* `perimeter_le_two_pi`, `curvatureGE_kCone_iff_not_isExceptional`: the condition on the perimeters
  excludes only some one-dimensional spaces.
* `curvatureLE_compl_apex_iff_length`, `curvatureGE_compl_apex_iff_length`: the cone without the
  apex.

## Tools

* `cevianDist_sideDist`, `sideDist_min_le_cevianDist`: the comparison for a triangle in a cone over
  a triangle of the unit sphere, and over a triangle of perimeter at least `2π`.
* `isCATOn_coneOver`, `isCBBOn_coneOver`, `isCATOn_of_mk_mem`, `isCBBOn_of_mk_mem`: the comparison
  in a part of the base and in the cone over it.
* `isLocalIsometryAt_map`, `isFlat_compl_apex`: local isometries of cones.

## Examples

* `isCATSpace_kCone_addCircle_iff`, `isCBBSpace_kCone_addCircle_iff`: circles.
* `isCATSpace_kCone_of_ordConnected`, `isCBBSpace_kCone_Icc_iff`: segments.
* `circularConeEquiv`, `isFlat_circularConeDiff`, `not_curvatureBoundedAbove_kCone_addCircle`: a
  circular cone in `ℝ³` has no upper curvature bound at its vertex and is flat elsewhere.
* `eventually_contractibleSpace_ball_diff_iff`, `isExtendibleBeyond_of_apply_eq_apex`: the cone over
  the line.

The example below: the cone over a circle of length `6` has curvature at least `0`, and the cone
over a circle of length `7` has curvature at most `0`; neither has both properties.
-/

public section

open Real TopComb.LengthSpaces TopComb.MetricCones

namespace TopComb.ConeCurvature

/-- The cone over a circle of length `6 < 2π`. -/
example : IsCBBSpace 0 (KCone 0 (AddCircle (6 : ℝ))) ∧
    ¬ IsCATSpace 0 (KCone 0 (AddCircle (6 : ℝ))) := by
  rw [isCBBSpace_kCone_addCircle_iff 0 (by norm_num),
    isCATSpace_kCone_addCircle_iff 0 (by norm_num)]
  constructor <;> linarith [pi_gt_three]

/-- The cone over a circle of length `7 > 2π`. -/
example : IsCATSpace 0 (KCone 0 (AddCircle (7 : ℝ))) ∧
    ¬ IsCBBSpace 0 (KCone 0 (AddCircle (7 : ℝ))) := by
  rw [isCBBSpace_kCone_addCircle_iff 0 (by norm_num),
    isCATSpace_kCone_addCircle_iff 0 (by norm_num)]
  constructor <;> linarith [pi_lt_d2]

end TopComb.ConeCurvature
