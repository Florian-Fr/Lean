module

public import TopComb.MetricCoverings.CompleteSpaces
public import TopComb.MetricCoverings.Examples
public import TopComb.MetricCoverings.UniversalCovers

/-!
# Coverings of length spaces: overview

This module imports the theory of local isometries, coverings and arcwise isometries of length
spaces. The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Sections 3.4 and 3.5. Distances have values in `[0, ∞]`, except in statements on geodesics,
curvature bounds and universal coverings.

## Maps

* `IsLocalIsometry f`: every point has a neighbourhood that `f` maps isometrically onto an open set.
  Local isometries of length spaces do not increase distances (`IsLocalIsometry.lipschitzWith`).
* `IsArcwiseIsometry f`: `f` preserves the length of all curves. Local isometries have this property
  (`IsLocalIsometry.isArcwiseIsometry`), and so have curves parametrized by arc length
  (`isArcwiseIsometry_restrict_of_hasUnitSpeedOn`). An arcwise isometry that is a local
  homeomorphism is a local isometry (`IsArcwiseIsometry.isLocalIsometry`), and one that is a
  homeomorphism is an isometry (`IsArcwiseIsometry.isometry_homeomorph`).

## The lifted metric

* `existsUnique_isLengthMetric_isLocalIsometry`: a length metric lifts along a local homeomorphism
  from a Hausdorff space in exactly one way; `liftEMetricSpace`, `liftMetricSpace` are the metrics.
* `isIsometricSMul_deck`, `isometry_of_comp_eq`: deck transformations, and all homeomorphisms over
  the base, are isometries.

## Coverings

* `two_mul_le_edist_of_isEvenlyCoveredSet`: distances in a fibre.
* `HasCurveLifting.exists_edist_lt`, `HasCurveLifting.edist_eq_infEDist`: lifts of points, and the
  distance of the base as a distance to fibres.
* `completeSpace_iff_of_isCoveringMap`: the covering space is complete if and only if the base is.
* `isCoveringMap_of_unique_radial_geodesics`: a criterion for a local isometry of a complete space
  to be a covering map; `exists_unique_lift_of_isLocalGeodesicOn`: lifts of geodesics.

## Groups of isometries

* `IsMetricOrbitMap.isQuotientCoveringMap`, `IsMetricOrbitMap.isLocalIsometry_of_free`: the
  projection to the space of orbits of a free action with discrete orbits.
* `IsMetricOrbitMap.isLocalIsometryAt_iff`, `IsMetricOrbitMap.isLocalIsometry_iff_free`: when the
  projection is a local isometry.
* `lengthMetric_correspondence`: length metrics on the base of a regular covering and invariant
  length metrics on the covering space.

## Universal coverings

* `universalCoverMetricSpace`: the lifted metric on `UniversalCover x₀`.
* `isIsometricSMul_fundamentalGroup`, `isMetricOrbitMap_proj`: the fundamental group acts by
  isometries, and the base is the space of orbits.
* `isCATSpace_universalCover`: the universal covering of a complete space of nonpositive curvature.
* `IsLocalIsometry.curvatureLE_iff`, `IsLocalIsometry.curvatureGE_iff`: curvature bounds are
  preserved by local isometries.

## Example

The pleat `pleat : ℝ → ℝ` runs from `-∞` to `0`, back to `-1`, and then to `∞`. It preserves the
length of all curves, and it is not a local isometry at `0`.
-/

public section

namespace TopComb.MetricCoverings

/-- A map that preserves the length of all curves need not preserve small distances: the pleat maps
`1` and `-1` to the same point. -/
theorem isArcwiseIsometry_pleat_and_apply_eq :
    IsArcwiseIsometry pleat ∧ pleat 1 = -1 ∧ pleat (-1) = -1 :=
  ⟨isArcwiseIsometry_pleat, pleat_of_mem_Icc ⟨zero_le_one, le_rfl⟩, pleat_of_le_zero (by norm_num)⟩

end TopComb.MetricCoverings
