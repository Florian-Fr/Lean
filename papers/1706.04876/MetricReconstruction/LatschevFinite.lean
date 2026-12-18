module

public import MetricReconstruction.LatschevGeneral

@[expose] public section

/-!
# Rips thickenings of finite approximations to a compact Riemannian manifold

For a finite approximating space, the weak Rips realization is homeomorphic
to the metric thickening. Transporting the realization theorem yields the
finite metric reconstruction theorem used in the scale and GH corollaries.
-/

noncomputable section

open Bundle Metric Real Set TopComb TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- For a finite metric space sufficiently close to a compact Riemannian manifold,
the closed Rips thickening is homotopy equivalent to the manifold, uniformly in
the scale band. -/
theorem finiteApprox_closedRips_thickening_reconstruction {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρR : ENNReal.ofReal (3 * R) < convexityRadius M) (hsmallR : √κ * (2 * R) ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {r : ℝ}, R / 2 < r → r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y] [Finite Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  classical
  obtain ⟨ε, hε, h⟩ := closedRips_realization_reconstruction hκ hK hR hρR hsmallR
  refine ⟨ε, hε, fun {r} hlow hupp Y _ _ S hS hdS => ?_⟩
  obtain ⟨e⟩ := h hlow hupp Y hS hdS
  let K := vietorisRipsLeComplex Y ((half_pos hR).trans hlow).le
  exact ⟨(ComplexThickening.realizationHomeomorph K).toHomotopyEquiv.symm.trans e⟩

end MetricReconstruction
