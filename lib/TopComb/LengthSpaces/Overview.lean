module

public import TopComb.LengthSpaces.Barycenters
public import TopComb.LengthSpaces.CartanHadamard
public import TopComb.LengthSpaces.FirstVariation
public import TopComb.LengthSpaces.HopfRinow
public import TopComb.LengthSpaces.ModelSpaces
public import TopComb.LengthSpaces.Products
public import TopComb.LengthSpaces.Reshetnyak

/-!
# Length spaces and curvature bounds: overview

This module imports the theory of length spaces with curvature bounds. Length spaces, geodesic
segments and geodesic spaces are `TauCeti.IsLengthSpace`, `TauCeti.IsGeodesicSegment` and
`TauCeti.IsGeodesicSpace`. The main source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001).

## Length spaces

* `isLengthSpace_iff_exists_approx_midpoint`, `isGeodesicSpace_iff_exists_midpoint`: a complete
  metric space is a length space, or a geodesic space, if and only if any two points have
  approximate midpoints, or midpoints.
* `isLengthSpace_completion`: the completion of a length space is a length space.
* `hopfRinow_cohnVossen`: **the theorem of Hopf, Rinow and Cohn-Vossen** for locally compact length
  spaces.

## Curvature bounds

Let `κ` be a real number. Upper and lower curvature bounds are defined by the comparison of a
triangle with the triangle that has the same sides in the plane of curvature `κ`. The definition
does not choose a model of this plane: the number `cevianDist κ a b p q` is the distance from a
vertex of the comparison triangle to a point of the opposite side, and `compAngle κ a b c` is the
comparison angle.

* `IsCATSpace κ X`, `IsCBBSpace κ X`: curvature at most, or at least, `κ` in the large, that is, for
  all triangles of perimeter less than `2π / √κ` (no condition for `κ ≤ 0`). For `κ = 0` these are
  TauCeti's classes `IsCATZeroSpace` and `IsCBBZeroSpace` (`isCATSpace_zero_iff`,
  `isCBBSpace_zero_iff`).
* `CurvatureLE κ X`, `CurvatureGE κ X`: the local bounds. Both come from the notions `IsCATOn κ U`
  and `IsCBBOn κ U` for a subset `U`.
* `isCATOn_iff_compAngle_le`, `isCATOn_iff_pi_le`, `isCBBOn_iff_le_compAngle`, `isCBBOn_iff_le_pi`:
  the forms with comparison angles. `isCATSpace_iff_upperAngle_le`,
  `isCBBSpace_iff_compAngle_le_upperAngle`: the forms with angles. `isCBBSpace_iff_quadruple`,
  `curvatureGE_iff_quadruple`: the form with four points.
* `IsCATSpace.mono_curvature`, `CurvatureLE.mono_curvature`, `CurvatureGE.anti_curvature`: change of
  `κ`.
* `AngSphere.dist_eq_cevianDist`, `HyperbolicSpace.dist_eq_cevianDist`: spheres and hyperbolic
  spaces satisfy both bounds, with `κ = 1` and `κ = -1`.

## Angles

* `HasAngle`, `upperAngle`: angles between curves; `upperAngle_le_add`: the triangle inequality.
* `CurvatureLE.exists_hasAngle`, `CurvatureGE.exists_hasAngle`: under a curvature bound the angle
  between two shortest paths exists.
* `eventually_dist_le_sub_mul_cos`, `IsCATSpace.hasDerivWithinAt_dist`: the first variation of the
  distance.

## Upper curvature bounds in the large

* `IsCATSpace.eqOn_of_isGeodesicSegment`, `IsCATSpace.isShortestOn_of_isLocalGeodesicOn`: geodesics
  of length less than `π / √κ` are shortest paths and are determined by their end points.
* `exists_projection`, `existsUnique_isCircumcenter`, `convexOn_dist_apply`: projections,
  circumcenters and the convexity of the distance in complete CAT(0) spaces.
* `exists_mem_fixedPoints_of_isBounded_orbit`: **the fixed point theorem of Bruhat and Tits**.
* `existsUnique_isFrechetBarycenter_two`, `edist_barycenters_le_wassersteinEDist`: barycenters of
  probability measures.

## Gluing and products

* `compAngle_add_compAngle_le`: Alexandrov's lemma for the angle at the apex.
* `isCATSpace_glueSpace`, `isCATSpace_wedge`: **Reshetnyak's gluing theorem** for all `κ`, with
  Mathlib's `Metric.GlueSpace`. `isCATSpace_of_isComplete_inter` is the form for a space that is the
  union of two closed subsets.
* `isCATZeroSpace_prod`, `isCBBZeroSpace_prod`: Euclidean products.

## From local to global bounds

* `isCATSpace_of_continuousOn`, `isCATSpace_of_properSpace`: the patchwork of Alexandrov. A space of
  curvature at most `κ` with unique shortest paths that depend continuously on the end point is a
  CAT(κ) space.
* `IsMetricLocalIsometry.isCoveringMap`: local isometries of complete spaces are covering maps.
* `isCATSpace_of_simplyConnectedSpace`: **the theorem of Cartan and Hadamard**. A complete simply
  connected length space of curvature at most `κ`, where `κ ≤ 0`, is a CAT(κ) space. No local
  compactness is assumed.
* `isCoveringMap_eval`, `contractibleSpace_geodesicsFrom`: the universal covering of a complete
  connected space of nonpositive curvature is the space of geodesics from a point; it is
  contractible.

## Example

`HyperbolicSpace.nonempty_fixedPoints_of_finite`: hyperbolic space is a CAT(-1) space, hence a
CAT(0) space, and it is complete; so a finite group of isometries of hyperbolic space has a fixed
point.
-/

public section

open TauCeti

namespace TopComb.LengthSpaces.HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hyperbolic space is a CAT(0) space. -/
instance : IsCATZeroSpace (HyperbolicSpace E) :=
  isCATSpace_zero_iff.1 (IsCATSpace.mono_curvature (κ := -1) (by norm_num))

/-- Every finite group of isometries of a hyperbolic space of finite dimension has a fixed point. -/
theorem nonempty_fixedPoints_of_finite [FiniteDimensional ℝ E] {G : Type*} [Group G] [Finite G]
    [MulAction G (HyperbolicSpace E)] [IsIsometricSMul G (HyperbolicSpace E)] :
    (MulAction.fixedPoints G (HyperbolicSpace E)).Nonempty :=
  LengthSpaces.nonempty_fixedPoints_of_finite

end TopComb.LengthSpaces.HyperbolicSpace
