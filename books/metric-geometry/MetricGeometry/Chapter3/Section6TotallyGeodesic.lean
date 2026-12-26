module

public import TopComb.TotallyGeodesicMaps.Overview

/-!
# Chapter 3, Section 6: totally geodesic submanifolds

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 90: Remark 3.6.8.

A submanifold is an embedding `f : N → M` of Riemannian manifolds that preserves the lengths of
tangent vectors: the metric of `N` is the metric induced by `M`. The second fundamental form
`secondFundamentalForm I' I f p` is the normal component of the covariant derivative in `M`, and a
principal curvature with respect to a normal vector `ν` is an eigenvalue of `⟪II(u, v), ν⟫`.
-/

@[expose] public section

open Bundle Manifold Set TauCeti TauCeti.Manifold TopComb.MetricCones TopComb.TotallyGeodesicMaps
open scoped ContDiff Manifold Topology

namespace MetricGeometry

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

/-- **Remark 3.6.8** (p. 90), first part: a submanifold of a Riemannian manifold is locally convex
if and only if the geodesics of the induced metric are geodesics of the ambient space. -/
theorem remark_3_6_8 (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (he : Topology.IsEmbedding f) :
    IsLocallyMetricallyConvex (range f) ↔
      ∀ (c : ℝ → N) (s : Set ℝ), IsOpen s → IsGeodesicCurveOn I' c s →
        IsGeodesicCurveOn I (f ∘ c) s :=
  (isTotallyGeodesic_tfae hf h he).out 1 2

/-- **Remark 3.6.8**, second part: a submanifold of a Riemannian manifold is totally geodesic if and
only if its second fundamental form vanishes. -/
theorem remark_3_6_8_secondFundamentalForm (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (he : Topology.IsEmbedding f) :
    IsLocallyMetricallyConvex (range f) ↔ ∀ p u v, secondFundamentalForm I' I f p u v = 0 :=
  (isTotallyGeodesic_tfae hf h he).out 1 3

/-- **Remark 3.6.8**, third part: the second fundamental form vanishes if and only if all principal
curvatures are zero. -/
theorem remark_3_6_8_principalCurvature (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (he : Topology.IsEmbedding f) :
    IsLocallyMetricallyConvex (range f) ↔ ∀ p, ∀ ν ∈ orthogonalNormalSpace I' I f p, ∀ κ,
      IsPrincipalCurvature I' I f p ν κ → κ = 0 :=
  (isTotallyGeodesic_tfae hf h he).out 1 4

omit [IsRiemannianManifold I' N] [I.Boundaryless] [IsRiemannianManifold I M] in
/-- **Remark 3.6.8**: the second fundamental form at `u`, `u` is the acceleration in `M` of the
geodesic of the submanifold with the velocity `u`. -/
theorem remark_3_6_8_acceleration (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) {c : ℝ → N} {s : Set ℝ}
    (hs : IsOpen s) (hc : IsGeodesicCurveOn I' c s) {t : ℝ} (ht : t ∈ s) :
    CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I M) (f ∘ c) t =
      secondFundamentalForm I' I f (c t) (curveVelocity I' c t) (curveVelocity I' c t) :=
  have h1 := (isGeodesicCurveOn_iff_of_isOpen hs).1 hc
  acceleration_comp_of_acceleration_eq_zero hf (inner_mfderiv_of_norm_mfderiv_eq h)
    (h1.1.contMDiffAt (hs.mem_nhds ht)) (h1.2 t ht)

end MetricGeometry
