module

public import TopComb.RiemannianMetrics.AlmostEuclidean
public import TopComb.RiemannianMetrics.AnglesOfCurves
public import TopComb.RiemannianMetrics.CommutingFields
public import TopComb.RiemannianMetrics.ConformalGeodesics
public import TopComb.RiemannianMetrics.ConstantCurvature
public import TopComb.RiemannianMetrics.CoordinateDerivatives
public import TopComb.RiemannianMetrics.Coordinates
public import TopComb.RiemannianMetrics.CovariantDerivativeAxioms
public import TopComb.RiemannianMetrics.DistanceDerivative
public import TopComb.RiemannianMetrics.EuclideanCoordinates
public import TopComb.RiemannianMetrics.FirstVariation
public import TopComb.RiemannianMetrics.InjectivityRadius
public import TopComb.RiemannianMetrics.IsometryRegularity
public import TopComb.RiemannianMetrics.LocalMinimality
public import TopComb.RiemannianMetrics.NormalCoordinates
public import TopComb.RiemannianMetrics.NormalSections
public import TopComb.RiemannianMetrics.SectionalCurvature
public import TopComb.RiemannianMetrics.SphericalRegions
public import TopComb.RiemannianMetrics.TangentDevelopable

/-!
# The metric geometry of Riemannian manifolds: overview

This module imports the theory of the folder `RiemannianMetrics`, which connects a Riemannian metric
with the distance that it induces. The source is D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry* (2001), Sections 5.1, 5.2 and 6.1 to 6.3. The manifolds have no boundary where
the exponential map occurs. Completeness is not assumed.

## Coordinates

* `coordVector`, `coordMetric`, `coeffE`, `coeffF`, `coeffG`: coordinate vectors and metric
  coefficients of a map `φ` from a vector space; `coordMetric_comp`: change of coordinates;
  `pathELength_comp`: the length of a curve in coordinates.
* `GeodesicEquations`, `isGeodesicCurveOn_comp_iff`: the differential equations of geodesics.
* `IsNormalCoordinateSystem.coordMetric_eq_zero`: the Gauss lemma for normal coordinates.
* `coeffs_vectorSpace`, `coeffs_polarMap`, `coeffs_sphericalMap`: maps into Euclidean spaces.

## Distances and angles

* `eventually_abs_dist_sub_norm_coordVector_le`: the distance is almost Euclidean near a point.
* `hasAngle_of_hasMFDerivWithinAt`: the angle of two curves is the angle of their velocities.
* `contMDiff_of_isometry`, `inner_mfderiv_of_isometry`: isometries are smooth and preserve the
  metric.
* `isArcwiseIsometry_of_norm_mvfderiv_eq`, `exists_normalSection`: surfaces in Euclidean spaces.
* `exists_planar_coordinates_of_tangent_developable`, `not_forall_inner_fderiv_eq_of_norm_eq`: flat
  surfaces, and regions of a sphere.

## Geodesics

* `injectivityRadius`, `injectivityRadius_pos`, `iInf_injectivityRadius_pos`.
* `isLocalGeodesicOn_Ioo_iff`: the locally shortest curves are the geodesics with unit speed;
  `exists_isOpen_forall_isShortestOn`: neighbourhoods in which geodesics are shortest and unique.
* `hasDerivAt_dist_comp`: the derivative of the distance to a moving point.
* `hasDerivAt_toReal_pathELength_of_inner_eq_zero`: the first variation of length.
* `deriv_deriv_of_isShortest_conformal`: the curvature of the geodesics of a conformal metric.

## Covariant derivative and curvature

* `IsCovariantDifferentiation`, `IsCovariantDifferentiation.along_eq`: the axioms of the covariant
  derivative, and its uniqueness; `coordNabla`, `two_mul_inner_coordNabla`: coordinates.
* `inner_curvatureTensor_eq_sectionalCurvature_mul`: the sectional curvature of a plane.
* `hasSectionalCurvatureAt_of_coeffG_eq_sq`: the curvature `-g'' / g` of `dx² + g(x)² dy²`.
* `coeffG_geodesicCircle_eq_curvatureSine_sq`, `pathELength_geodesicCircle_eq_curvatureSine`: polar
  coordinates and circles in constant curvature.

## Example

A circular cone has the metric `dx² + c² x² dy²`, where `x` is the distance from the apex. It is
flat outside the apex.
-/

public section

open Bundle CovariantDerivative Filter Manifold TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Cones are flat**: a surface with the metric `dx² + c² x² dy²` near the point with the
coordinates `z`, where `c ≠ 0` and `z.1 ≠ 0`, has curvature zero at this point. -/
theorem hasSectionalCurvatureAt_zero_of_cone (hdim : Module.finrank ℝ E = 2) {φ : ℝ × ℝ → M}
    {z : ℝ × ℝ} {c : ℝ} (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 φ z) (hc : c ≠ 0) (hz : z.1 ≠ 0)
    (hE : ∀ᶠ w in 𝓝 z, coeffE I φ w = 1) (hF : ∀ᶠ w in 𝓝 z, coeffF I φ w = 0)
    (hG : ∀ᶠ w in 𝓝 z, coeffG I φ w = (c * w.1) ^ 2) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I)
      (φ z) 0 := by
  have hinj := (injective_coordVector_iff hE.self_of_nhds hF.self_of_nhds).2 (by
    rw [hG.self_of_nhds]
    exact pow_ne_zero 2 (mul_ne_zero hc hz))
  have h := hasSectionalCurvatureAt_of_coeffG_eq_sq hdim (g := fun x ↦ c * x) (g' := fun _ ↦ c)
    (g'' := 0) hφ hinj hE hF hG
    (Eventually.of_forall fun x ↦ by simpa using (hasDerivAt_id' x).const_mul c)
    (hasDerivAt_const z.1 c)
  simpa using h

end TopComb.RiemannianMetrics
