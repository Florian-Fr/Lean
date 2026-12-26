module

public import TopComb.PeriodicMetrics.Overview

/-!
# Chapter 8, Section 5: asymptotic volumes of periodic metrics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.5.3, pp. 304–305.

A `ℤⁿ`-periodic Riemannian metric on `ℝⁿ` is a continuous Riemannian metric on the manifold
`Fin n → ℝ` such that the translations by the vectors of `ℤⁿ` preserve the lengths of tangent
vectors, `IsPeriodicRiemannian (integerLattice n)`. Its distance function is
`riemannianPeriodicMetric h`, a periodic length metric, and `Vol_d` is the Riemannian volume. By
`TopComb.MetricVolume.riemannianVolume_eq_euclideanHausdorffMeasure` this is the `n`-dimensional
Hausdorff measure of the distance.

For other periodic length metrics the volume is any `ℤⁿ`-invariant measure that is finite on compact
sets.
-/

@[expose] public section

open Filter Module Set Metric Topology TauCeti MeasureTheory Bundle Manifold TopComb.PeriodicMetrics

namespace MetricGeometry

section Riemannian

variable {n : ℕ} [RiemannianBundle (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x)]
  [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x)]

/-- **Definition 8.5.17** (p. 304): the asymptotic volume `Ω (d)` of a periodic Riemannian metric is
the limit of `Vol_d (B_r (x)) / r ^ n` for `r → ∞`, where `x` is an arbitrary point and `B_r (x)` is
the ball of the metric `d`. -/
theorem definition_8_5_17 (h : IsPeriodicRiemannian (integerLattice n)) (x : Fin n → ℝ) (Ω : ℝ) :
    Ω = (riemannianPeriodicMetric h).asymptoticVolume
        (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) ↔
      Tendsto (fun r : ℝ ↦ (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)).real
        {y | (riemannianPeriodicMetric h).dist x y < r} / r ^ n) atTop (𝓝 Ω) := by
  have := h.vaddInvariantMeasure
  have key := (riemannianPeriodicMetric h).tendsto_asymptoticVolume
    (ν := riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) x
  rw [finrank_fin_fun] at key
  exact ⟨fun h' ↦ h' ▸ key, fun h' ↦ tendsto_nhds_unique h' key⟩

/-- **Proposition 8.5.18** (p. 305): the asymptotic volume of a `ℤⁿ`-periodic Riemannian metric `d`
exists, does not depend on the point `x`, and is equal to `Vol_d (Iⁿ) * μ (D)`, where
`Iⁿ = [0, 1]ⁿ`, `μ` is the Lebesgue measure, and `D` is the unit ball of the stable norm. It is
positive. -/
theorem proposition_8_5_18 (h : IsPeriodicRiemannian (integerLattice n)) :
    (∀ x, Tendsto (fun r : ℝ ↦ (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)).real
        {y | (riemannianPeriodicMetric h).dist x y < r} / r ^ n) atTop
      (𝓝 ((riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)).real (Icc 0 1) *
        volume.real {v | (riemannianPeriodicMetric h).stableNorm v ≤ 1}))) ∧
      0 < (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)).real (Icc 0 1) *
        volume.real {v | (riemannianPeriodicMetric h).stableNorm v ≤ 1} := by
  have := h.vaddInvariantMeasure
  have key (x : Fin n → ℝ) := tendsto_measureReal_ball_div_pow_integerLattice
    (riemannianPeriodicMetric h) (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) x
  rw [measureReal_cube_eq (riemannianVolume_absolutelyContinuous volume)] at key
  exact ⟨key, (riemannian_asymptoticVolume_pos h).trans_eq
    ((definition_8_5_17 h 0 _).2 (key 0)).symm⟩

end Riemannian

/-- **Proposition 8.5.18** (p. 305) for every `ℤⁿ`-periodic length metric `d` and every
`ℤⁿ`-invariant measure `ν` that is finite on compact sets: `ν (B_r (x)) / r ^ n` tends to
`ν ([0, 1)ⁿ) * μ (D)`. -/
theorem proposition_8_5_18_of_invariant_measure {n : ℕ} (d : PeriodicMetric (integerLattice n))
    [IsLengthSpace d.Space] (ν : Measure (Fin n → ℝ)) [VAddInvariantMeasure (integerLattice n) _ ν]
    [IsFiniteMeasureOnCompacts ν] (x : Fin n → ℝ) :
    Tendsto (fun r : ℝ ↦ ν.real {y | d.dist x y < r} / r ^ n) atTop
      (𝓝 (ν.real (univ.pi fun _ ↦ Ico (0 : ℝ) 1) * volume.real {v | d.stableNorm v ≤ 1})) :=
  tendsto_measureReal_ball_div_pow_integerLattice d ν x

end MetricGeometry
