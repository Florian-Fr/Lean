module

public import MetricReconstruction.LatschevCompact
public import MetricReconstruction.OpenGeneralHomotopyEquivalence

/-!
# Open Vietoris–Rips reconstruction with an inclusive upper scale

Latschev's Theorem 1.1 (2001) and Adams–Karassev–Virk, Corollary 3.5 (arXiv:2512.23108).
Take half the compact reconstruction threshold to include the right endpoint. The
comparison identifies the ordinary realization and the metric thickening at exactly
the same scale. Both conclusions allow arbitrary metric approximants.
-/

@[expose] public section

open AbstractSimplicialComplex Bundle Metric Set TopComb
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

include I

/-- **Corollary 3.5 of arXiv:2512.23108**, for every metric space sufficiently close
to a compact boundaryless Riemannian manifold. -/
theorem rips_metric_reconstruction_Ioc :
    ∃ R > 0, ∀ r ∈ Ioc (0 : ℝ) R, ∃ η > 0,
      ∀ (Y : Type*) [MetricSpace Y], correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨R, hR, h⟩ := exists_openClosedRips_reconstruction_scale_of_compactSpace I M
  refine ⟨R / 2, half_pos hR, fun r hr ↦ ?_⟩
  obtain ⟨η, hη, hrec⟩ := h r ⟨hr.1, hr.2.trans_lt (half_lt_self hR)⟩
  exact ⟨η, hη, fun Y _ hd ↦ (hrec Y hd).1⟩

/-- **Latschev's Theorem 1.1** (Arch. Math. 77, 2001). The ordinary realization of the
strict Rips complex of a close metric approximant reconstructs the manifold. -/
theorem open_realization_reconstruction_Ioc :
    ∃ R > 0, ∀ r (hr : r ∈ Ioc (0 : ℝ) R), ∃ η > 0,
      ∀ (Y : Type*) [MetricSpace Y], correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty ((vietorisRipsLtComplex Y hr.1).Realization ≃ₕ M) := by
  obtain ⟨R, hR, h⟩ := rips_metric_reconstruction_Ioc I M
  refine ⟨R, hR, fun r hr ↦ ?_⟩
  obtain ⟨η, hη, hrec⟩ := h r hr
  refine ⟨η, hη, fun Y _ hd ↦ ?_⟩
  obtain ⟨e⟩ := hrec Y hd
  obtain ⟨b, -⟩ := toThickening_openRips_homotopyEquiv (X := Y) hr.1
  exact ⟨b.trans e⟩

end MetricReconstruction
