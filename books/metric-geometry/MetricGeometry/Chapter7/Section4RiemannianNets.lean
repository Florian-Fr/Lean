module

public import TopComb.LengthSpaceLimits.RiemannianNets

/-!
# Chapter 7, Section 4: nets in Riemannian manifolds

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 7.4.16, p. 265.

A Riemannian manifold is a manifold `M` without boundary with a model `I : ModelWithCorners ℝ E H`,
a continuous Riemannian metric, and the distance `IsRiemannianManifold I M` given by the lengths of
curves. The dimension is `finrank ℝ E`. The Riemannian volume is `TauCeti.riemannianVolume I M`.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Module TauCeti TopComb.LengthSpaceLimits
open scoped ENNReal Manifold

namespace MetricGeometry

/-- **Exercise 7.4.16** (p. 265): for each `n` there is a constant `C > 0` such that each compact
Riemannian manifold `M` of dimension `n` contains for all sufficiently small `ε > 0` an `ε`-net with
at most `C ε⁻ⁿ Vol(M)` points. -/
theorem exercise_7_4_16 (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type*) [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
      [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
      [MeasurableSpace M] [BorelSpace M] [CompactSpace M], finrank ℝ E = n →
        ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ s : Finset M,
          (∀ x, ∃ y ∈ s, edist x y ≤ ENNReal.ofReal ε) ∧
            (s.card : ℝ≥0∞) ≤ ENNReal.ofReal (C * (ε ^ n)⁻¹) * riemannianVolume I M univ := by
  refine ⟨netConstant n, netConstant_pos n, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ _ _ _ _ hn
  subst hn
  exact exists_forall_exists_finset_net I M

end MetricGeometry
