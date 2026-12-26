module

public import TopComb.MetricCurves.FinslerLength

/-!
# Chapter 5, Section 1: Finsler length structures

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.1.1, pp. 139–140.

A Finsler metric on an open subset `Ω` of a finite-dimensional normed space `E` is a continuous
function `G(x, v)` on `Ω × E` such that `G(x, ·)` is a norm for every `x ∈ Ω`
(`TopComb.MetricCurves.IsFinsler` and the triangle inequality). The length of a piecewise
continuously differentiable curve `γ` in `Ω` is the integral of `G(γ(t), γ'(t))`.
-/

@[expose] public section

open Set MeasureTheory TopComb.LengthStructures TopComb.MetricCurves
open scoped ENNReal

namespace MetricGeometry

/-- **Exercise 5.1.1** (p. 140): the length structure of a Finsler metric is lower semi-continuous,
and it is induced by its intrinsic metric: the length of a piecewise continuously differentiable
curve is its length in the metric space of the intrinsic metric. -/
theorem exercise_5_1_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : E → E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hG : IsFinsler G Ω)
    (hadd : ∀ x ∈ Ω, ∀ v w, G x (v + w) ≤ G x v + G x w) :
    hG.lengthStructure.IsCompatible ∧ hG.lengthStructure.IsLowerSemicontinuous ∧
      ∀ (γ : ℝ → Ω) (a b : ℝ), IsPiecewiseC1 (fun t ↦ (γ t : E)) a b →
        ∫⁻ t in Ioc a b, ENNReal.ofReal (G (γ t) (deriv (fun t ↦ (γ t : E)) t)) =
          eVariationOn (hG.lengthStructure.toSpace ∘ γ) (Icc a b) :=
  ⟨hG.isCompatible hΩ, (hG.isLowerSemicontinuous_iff hΩ).2 hadd, fun _ _ _ hγ ↦
    hG.len_eq_eVariationOn_toSpace hΩ hadd (hG.lengthStructure_adm_iff.2 hγ)⟩

end MetricGeometry
