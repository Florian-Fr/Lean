module

public import TopComb.SystolicGeometry.ProjectivePlanes
public import TopComb.SystolicGeometry.Tori
public import TopComb.PeriodicMetrics.RiemannianMetrics
import TopComb.SystolicGeometry.VolumeGrowth
import TopComb.MetricVolume.HausdorffVolume
import TopComb.LengthStructures.FiniteDistance
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace

/-!
# Riemannian surfaces and periodic Riemannian metrics

The inequalities of this folder for Riemannian manifolds. The metric is only assumed to be
continuous. That the surfaces are
compact follows from the homeomorphism; it is an assumption of the statements because the Riemannian
volume is defined for Lindelöf spaces.

* `ofReal_mul_le_riemannianVolume_of_homeomorph_sphere`: a lower bound for the area of a sphere in
  terms of the distances of four points.
* `systole_sq_le_riemannianVolume_of_homeomorph_realProjectivePlane`,
  `systole_sq_le_riemannianVolume_of_homeomorph_torus`: `sys(M)² ≤ 4 area(M)` for projective planes
  and tori.
* `two_div_pow_le_riemannian_asymptoticVolume`: the asymptotic volume of a periodic Riemannian
  metric of dimension `n` is at least `(2 / n)ⁿ`.
* `two_pow_mul_le_riemannian_asymptoticVolume_mul`: `2ⁿ μ D ≤ Ω(d) μ Q` for parallelepipeds `Q` that
  contain the unit ball `D` of the stable norm.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Module TauCeti
open TopComb.PeriodicMetrics TopComb.MetricVolume
open scoped ENNReal MeasureTheory Manifold

namespace TopComb.SystolicGeometry

section Surfaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Four points on a Riemannian sphere.** For points `a, b, c, d` of a Riemannian manifold of
dimension two that is homeomorphic to the sphere, let `s = |ac| + |bd| - |ab| - |cd|` and
`t = |ac| + |bd| - |bc| - |da|`. If `s` is nonnegative, then the area is at least `s t / 2`. -/
theorem ofReal_mul_le_riemannianVolume_of_homeomorph_sphere (hE : finrank ℝ E = 2)
    (e : M ≃ₜ TwoSphere) (a b c d : M)
    (hs : 0 ≤ (edist a c).toReal + (edist b d).toReal - (edist a b).toReal - (edist c d).toReal) :
    ENNReal.ofReal
      (((edist a c).toReal + (edist b d).toReal - (edist a b).toReal - (edist c d).toReal) *
        ((edist a c).toReal + (edist b d).toReal - (edist b c).toReal - (edist d a).toReal) / 2) ≤
      riemannianVolume I M univ := by
  have := simplyConnectedSpace_of_homeomorph_sphere e
  have : IsLengthSpace M := Manifold.isLengthSpace I
  have hν := hasLipschitzVolumeBound_riemannianVolume I M hE
  let : MetricSpace M := LengthStructures.metricSpaceOfPreconnectedSpace M
  exact ofReal_mul_le_of_homeomorph_sphere hν e a b c d hs

/-- **The systolic inequality for Riemannian projective planes**: `sys(M)² ≤ 4 area(M)` for a
Riemannian manifold `M` of dimension two that is homeomorphic to the real projective plane. -/
theorem systole_sq_le_riemannianVolume_of_homeomorph_realProjectivePlane (hE : finrank ℝ E = 2)
    (e : M ≃ₜ RealProjectiveSpace 2) : systole M ^ 2 ≤ 4 * riemannianVolume I M univ := by
  have : IsLengthSpace M := Manifold.isLengthSpace I
  have hν := hasLipschitzVolumeBound_riemannianVolume I M hE
  rw [riemannianVolume_eq_euclideanHausdorffMeasure, hE] at hν ⊢
  exact systole_sq_le_of_homeomorph_realProjectivePlane hν e

/-- **The systolic inequality for Riemannian tori**: `sys(M)² ≤ 4 area(M)` for a Riemannian manifold
`M` of dimension two that is homeomorphic to the torus `S¹ × S¹`. -/
theorem systole_sq_le_riemannianVolume_of_homeomorph_torus (hE : finrank ℝ E = 2)
    (e : M ≃ₜ Circle × Circle) : systole M ^ 2 ≤ 4 * riemannianVolume I M univ := by
  have : IsLengthSpace M := Manifold.isLengthSpace I
  have hν := hasLipschitzVolumeBound_riemannianVolume I M hE
  rw [riemannianVolume_eq_euclideanHausdorffMeasure, hE] at hν ⊢
  exact systole_sq_le_of_homeomorph_torus hν e

end Surfaces

section Periodic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [RiemannianBundle (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)]
  [IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)]
  [MeasurableSpace V] [BorelSpace V] {L : Submodule ℤ V}

/-- The volume of a periodic Riemannian metric has a Lipschitz volume bound for its distance. -/
theorem hasLipschitzVolumeBound_riemannianPeriodicMetric (h : IsPeriodicRiemannian L) {n : ℕ}
    (hn : finrank ℝ V = n) :
    @HasLipschitzVolumeBound n V (riemannianPeriodicMetric h).toMetricSpace.toPseudoEMetricSpace _
      (riemannianVolume 𝓘(ℝ, V) V) :=
  letI : MetricSpace V := MetricSpace.ofRiemannianMetric 𝓘(ℝ, V) V
  hasLipschitzVolumeBound_riemannianVolume 𝓘(ℝ, V) V hn

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- **A lower bound for the volume growth of periodic Riemannian metrics** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 8.5.20): the asymptotic volume of a periodic
Riemannian metric on a vector space of dimension `n` is at least `(2 / n)ⁿ`. -/
theorem two_div_pow_le_riemannian_asymptoticVolume (h : IsPeriodicRiemannian L) :
    (2 / finrank ℝ V : ℝ) ^ finrank ℝ V ≤
      (riemannianPeriodicMetric h).asymptoticVolume (riemannianVolume 𝓘(ℝ, V) V) :=
  haveI := h.vaddInvariantMeasure
  two_div_pow_le_asymptoticVolume _ (hasLipschitzVolumeBound_riemannianPeriodicMetric h rfl)

/-- **Asymptotic volumes and parallelepipeds**: if the parallelepiped `Q = T ([-1, 1]ⁿ)` contains
the unit ball `D` of the stable norm of a periodic Riemannian metric, then `2ⁿ μ D ≤ Ω(d) μ Q`. -/
theorem two_pow_mul_le_riemannian_asymptoticVolume_mul (h : IsPeriodicRiemannian L) {n : ℕ}
    (T : (Fin n → ℝ) ≃L[ℝ] V)
    (hT : ∀ v i, |T.symm v i| ≤ (riemannianPeriodicMetric h).stableNorm v) (μ : Measure V)
    [μ.IsAddHaarMeasure] :
    2 ^ n * μ.real {v | (riemannianPeriodicMetric h).stableNorm v ≤ 1} ≤
      (riemannianPeriodicMetric h).asymptoticVolume (riemannianVolume 𝓘(ℝ, V) V) *
        μ.real (T '' Icc (-1) 1) :=
  haveI := h.vaddInvariantMeasure
  two_pow_mul_le_asymptoticVolume_mul _ (hasLipschitzVolumeBound_riemannianPeriodicMetric h
    (by rw [← T.toLinearEquiv.finrank_eq, finrank_fin_fun])) T hT μ

end Periodic

end TopComb.SystolicGeometry
