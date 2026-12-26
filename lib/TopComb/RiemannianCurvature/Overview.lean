module

public import TopComb.RiemannianCurvature.ConvexBalls
public import TopComb.RiemannianCurvature.CurvatureAtPoint
public import TopComb.RiemannianCurvature.CurvatureBounds
public import TopComb.RiemannianCurvature.HingeComparison
public import TopComb.RiemannianCurvature.LocalLipschitz
public import TopComb.RiemannianCurvature.ModelDistance
public import TopComb.RiemannianCurvature.PointwiseRauch
public import TopComb.RiemannianCurvature.PolarMaps
public import TopComb.RiemannianCurvature.SmallTriangles
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TopComb.Globalization.Toponogov

/-!
# Riemannian manifolds as spaces of bounded curvature: overview

The folder proves that bounds for the sectional curvature of a Riemannian manifold are equivalent to
the comparison of small triangles with the triangles in the plane of constant curvature. All
statements hold for manifolds of any dimension, for every real `κ`, and without completeness.

## The model space

* `modelDist κ u v`: the distance of `exp_o u` and `exp_o v` in the space of constant curvature `κ`,
  as a function of two vectors `u`, `v` of the tangent space at `o`, that is, the third side of the
  triangle with the sides `‖u‖`, `‖v‖` and the angle of `u` and `v`.
* `modelSq κ x z`: the squared length of the vector `z` at `x` for the metric of the model space in
  exponential coordinates. `hasMetricDifferentialAt_modelDist`: near `x` the distance `modelDist`
  is given by `modelSq` up to an error of higher order.

## Comparison near a point

* `modelSq_le_norm_mfderiv_riemannianExp_sq`, `norm_mfderiv_riemannianExp_sq_le_modelSq`: the metric
  in exponential coordinates for curvature at most, or at least, `κ` along a radial geodesic.
* `modelDist_le_dist_riemannianExp_of_forall`, `dist_riemannianExp_le_modelDist_of_forall`: hinges
  in a normal ball.
* `dist_polarMap_le`, `le_dist_polarMap`: the map `exp_q ∘ Φ ∘ exp_p⁻¹` between two manifolds whose
  curvatures are separated by `κ`. `dist_riemannianExp_eq_modelDist`: constant curvature.

## The equivalence

* `curvatureLE_iff_sectionalCurvatureLE`, `curvatureGE_iff_sectionalCurvatureGE`: **the sectional
  curvature is at most (at least) `κ` if and only if the manifold is a length space of curvature at
  most (at least) `κ`**. The local statements are `exists_isCATOn_ball`, `exists_isCBBOn_ball`,
  `IsCATOn.sectionalCurvatureLEAt` and `IsCBBOn.sectionalCurvatureGEAt`.

## Consequences

* `curvatureBoundedAbove`, `curvatureBoundedBelow`: every Riemannian manifold has curvature bounded
  above and below in the sense of comparison triangles.
* `exists_forall_geodesicallyConvex_ball`: small balls are geodesically convex, uniformly on compact
  sets.
* `CurvatureLE.exists_mem_nhds_sideDist_le`, `CurvatureGE.exists_mem_nhds_le_sideDist`,
  `CurvatureLE.exists_mem_nhds_angle_sum_le`, `CurvatureGE.exists_mem_nhds_le_angle_sum`: small
  hinges and the angles of small triangles in metric spaces of bounded curvature.

The example at the end combines the equivalence with the globalization theorem for metric spaces:
this is the theorem of Toponogov for complete Riemannian manifolds.

The main reference is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections
6.5 and 9.1.
-/

public section

open Bundle CovariantDerivative TauCeti.Manifold TopComb.CurvatureComparison TopComb.LengthSpaces
open scoped ContDiff Manifold

namespace TopComb.RiemannianCurvature

/-- **Example, the theorem of Toponogov**: in a complete Riemannian manifold with sectional
curvature at least `κ` all triangles, not only the small ones, satisfy the comparison for curvature
at least `κ`. -/
theorem isCBBSpace_of_sectionalCurvatureGE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [CompleteSpace M] {κ : ℝ} (h : SectionalCurvatureGE I M κ) : IsCBBSpace κ M :=
  have := (curvatureGE_iff_sectionalCurvatureGE I M κ).2 h
  have := isGeodesicSpace_of_completeSpace (I := I) (M := M)
  Globalization.isCBBSpace_of_curvatureGE

end TopComb.RiemannianCurvature
