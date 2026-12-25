module

public import MetricReconstruction.LatschevCompact

import MetricReconstruction.OpenGeneralHomotopyEquivalence

@[expose] public section

/-!
# Hausmann's theorem for Riemannian manifolds

J.-C. Hausmann, *On the Vietoris–Rips complexes and a cohomology theory for metric spaces*, Ann. of
Math. Stud. 138 (1995), 175–188, Theorem 3.5: the Vietoris–Rips complex of a compact Riemannian
manifold `M` at a small scale is homotopy equivalent to `M`. Here the complex has the weak topology of a simplicial complex.

`MetricReconstruction.nonempty_homotopyEquiv_realization_vietorisRipsLt` gives an explicit range of
scales for a complete Riemannian manifold in terms of the convexity radius and an upper bound for
the sectional curvature, and `MetricReconstruction.exists_realization_vietorisRipsLt_scale` is the
statement for compact manifolds. The equivalence is the composition of the barycentric map to the
metric thickening and of the Karcher mean.
-/

noncomputable section

open AbstractSimplicialComplex Bundle Metric Real Set TopComb TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- **Hausmann's theorem for complete Riemannian manifolds.** Let the sectional curvature of `M` be
at most `κ`, let `3 * r` be less than the convexity radius, and let `√κ * (2 * r) < π / 2`. Then the
realization of the Vietoris–Rips complex of `M` at the scale `r` is homotopy equivalent to `M`. -/
theorem nonempty_homotopyEquiv_realization_vietorisRipsLt [CompleteSpace M] {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hrκ : √κ * (2 * r) < π / 2) :
    Nonempty ((vietorisRipsLtComplex M hr).Realization ≃ₕ M) := by
  obtain ⟨e, -⟩ := karcherHomotopyEquiv_riemannian_vietorisRipsLt hκ hr hK hρ hrκ
  obtain ⟨c, -⟩ := toThickening_openRips_homotopyEquiv (X := M) hr
  exact ⟨c.trans e⟩

variable (I M) in
include I in
/-- **Hausmann's theorem for compact Riemannian manifolds.** For every sufficiently small `r > 0`
the realization of the Vietoris–Rips complex of a compact Riemannian manifold `M` at the scale `r`
is homotopy equivalent to `M`. -/
theorem exists_realization_vietorisRipsLt_scale [CompactSpace M] :
    ∃ R > 0, ∀ r (hr : r ∈ Ioo (0 : ℝ) R),
      Nonempty ((vietorisRipsLtComplex M hr.1).Realization ≃ₕ M) := by
  obtain ⟨R, hR, h⟩ := exists_karcherReconstruction_scale_of_compactSpace I M
  refine ⟨R, hR, fun r hr ↦ ?_⟩
  obtain ⟨⟨e⟩, -⟩ := h r hr
  obtain ⟨c, -⟩ := toThickening_openRips_homotopyEquiv (X := M) hr.1
  exact ⟨c.trans e⟩

end MetricReconstruction
