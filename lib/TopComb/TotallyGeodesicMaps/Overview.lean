module

public import TopComb.TotallyGeodesicMaps.LocalConvexity
public import TopComb.TotallyGeodesicMaps.SecondFundamentalForm

/-!
# Totally geodesic submanifolds: overview

Let `f : N → M` be a smooth map of Riemannian manifolds that preserves the lengths of tangent
vectors, for example the inclusion of a submanifold with the induced metric.

* `coordHessian`, `alongCurve_coordVector`: the covariant derivative of a field `dψ(v)` along
  `ψ ∘ x` in coordinates.
* `secondFundamentalForm I' I f p`: the second fundamental form, a symmetric bilinear map with
  values in the normal space (`secondFundamentalForm_comm`, `secondFundamentalForm_add_right`,
  `secondFundamentalForm_mem`). It is the normal component of the covariant derivative in `M`
  (`starProjection_alongCurve`), and `IsPrincipalCurvature` describes its eigenvalues.
* `eventually_dist_le_mul_dist`: for nearby points the distance in `N` and the distance of the
  images in `M` have a quotient close to `1`.
* `edist_le_eVariationOn`: a curve in the image of an embedding is at least as long as the distance
  in `N` of its ends.
* `isTotallyGeodesic_tfae`: the image of an embedding is locally convex if and only if `f` maps
  geodesics to geodesics, if and only if the second fundamental form vanishes, if and only if all
  principal curvatures are zero.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Remark 3.6.8.
-/

public section

open Bundle Manifold Set TauCeti TauCeti.Manifold TopComb.MetricCones
open scoped ContDiff Manifold Topology

namespace TopComb.TotallyGeodesicMaps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : N ↦ TangentSpace I' x)] [IsRiemannianManifold I' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {f : N → M}

/-- **Totally geodesic submanifolds.** For an isometric embedding `f : N → M` of Riemannian
manifolds the following are equivalent: the image is locally convex; the geodesics of the induced
metric are geodesics of `M`; the second fundamental form is zero; all principal curvatures are zero
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 3.6.8). -/
theorem isTotallyGeodesic_tfae (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (he : Topology.IsEmbedding f) :
    List.TFAE [IsLocallyMetricallyConvex (range f),
      ∀ (c : ℝ → N) (s : Set ℝ), IsOpen s → IsGeodesicCurveOn I' c s →
        IsGeodesicCurveOn I (f ∘ c) s,
      ∀ p u v, secondFundamentalForm I' I f p u v = 0,
      ∀ p, ∀ ν ∈ orthogonalNormalSpace I' I f p, ∀ κ,
        IsPrincipalCurvature I' I f p ν κ → κ = 0] := by
  tfae_have 1 ↔ 2 := isLocallyMetricallyConvex_range_iff hf h he
  tfae_have 3 ↔ 2 :=
    forall_secondFundamentalForm_eq_zero_iff hf (inner_mfderiv_of_norm_mfderiv_eq h)
  tfae_have 3 ↔ 4 :=
    forall_congr' fun p ↦ secondFundamentalForm_eq_zero_iff_principalCurvature hf p
  tfae_finish

end TopComb.TotallyGeodesicMaps
