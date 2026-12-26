module

public import TopComb.MetricAngles.Curves
public import TopComb.MetricAngles.Directions
public import TopComb.MetricAngles.EuclideanCurves
public import TopComb.MetricAngles.UnitSpeedZigzag
public import TopComb.MetricAngles.NormedSpaces
public import TopComb.MetricAngles.Semicontinuity
public import TopComb.MetricAngles.VariationInequality
public import TopComb.MetricAngles.FirstVariation
public import TopComb.MetricAngles.DistanceFromSets
public import TopComb.MetricAngles.ConvexDerivatives
public import TopComb.MetricAngles.ConvexityClasses
public import TopComb.MetricAngles.DistanceClasses

/-!
# Angles and the first variation formula in metric spaces

This folder continues the theory of angles in `TopComb.LengthSpaces`, where the angle
`TopComb.LengthSpaces.HasAngle` and the upper angle `TopComb.LengthSpaces.upperAngle` of two curves
with a common starting point are defined. The curvature bounds are
`TopComb.LengthSpaces.CurvatureLE` and `TopComb.LengthSpaces.CurvatureGE`, for every real `κ`.

## Angles between curves and the space of directions

* `upperAngle_triangle`: the triangle inequality for upper angles of curves.
* `upperAngle_eq_of_upperAngle_eq_zero`: curves that form the angle zero have the same upper angles
  with every third curve.
* `HasDirection`: a curve has a direction if it forms an angle with itself;
  `IsLocalGeodesicOn.hasDirection`: geodesics have a direction.
* `DirectedCurve`, `CurveDirection`: the space of the directions of all curves at a point, with the
  upper angle as distance.
* `SpaceOfDirections`: **the space of directions at a point**, the completion of the space of the
  directions of shortest paths; `spaceOfDirectionsEquiv`: it is invariant under dilations.

## Euclidean and normed spaces

* `hasAngle_of_hasDerivWithinAt`: the angle between curves with one-sided derivatives.
* `exists_hasAngle_iff`: in the plane the angle exists if and only if both curves have a tangent
  direction.
* `hasAngle_zigzag`, `not_differentiableWithinAt_zigzag`: a path with unit speed that has a
  direction but no derivative.
* `forall_hasAngle_iff_parallelogram`: all angles between rays exist in a normed space if and only
  if the norm satisfies the parallelogram law.
* `PlaneOfThreePaths`, `not_hasAngle_logarithmicSpiral`: examples of angles that do not exist.

## Semicontinuity of angles

* `limsup_upperAngle_le_of_curvatureLE`, `le_liminf_upperAngle_of_curvatureGE`: the angle between
  shortest paths is upper semicontinuous for curvature bounded above and lower semicontinuous for
  curvature bounded below.

## The first variation formula

* `eventually_dist_le_sub_dist_mul_cos`, `limsup_dist_div_le_infAngle`: the inequality that holds
  in every metric space.
* `tendsto_dist_div`, `tendsto_dist_dist_div`: the formula for one and for two moving end points, in
  spaces of curvature at most `κ` or at least `κ`.
* `hasDerivWithinAt_dist`, `hasDerivWithinAt_infDist`, `exists_hasDerivWithinAt_dist_dist`: **the
  right derivative of the distance from a point, from a closed set, and between two curves**, in
  proper geodesic spaces with a curvature bound.
* `isLeast_upperAngle_of_tendsto`: limits of shortest paths form the smallest angle.

## Convexity relative to a class of functions

* `IsConvexRel`, `IsConcaveRel`: the definitions; `isConvexRel_affine_iff`,
  `isConvexRel_parabola_iff`: affine functions and parabolas.
* `isConvexRel_euclidean_iff`, `isConcaveRel_euclidean_iff`, `support_euclidean_iff`,
  `isConvexRel_euclidean_iff_second_deriv`: the class of the distance functions along lines in the
  plane.
* `isCATSpace_iff_isConvexRel`, `isCBBSpace_iff_isConcaveRel`, `curvatureLE_iff_isConvexRel`,
  `curvatureGE_iff_isConcaveRel`: **curvature bounds are equivalent to the convexity or concavity of
  the distance functions along shortest paths relative to the distance functions along lines in the
  plane of curvature `κ`.**

## Reference

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in Mathematics 33,
American Mathematical Society, 2001, Sections 3.6, 4.3, 4.4 and 4.5.
-/
