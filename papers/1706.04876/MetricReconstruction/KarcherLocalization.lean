module

public import MetricReconstruction.Frechet

@[expose] public section

/-!
# Existence and localization of finite-law Fréchet barycenters

A Karcher mean is a global minimizer of the finite-law Karcher energy, interpreted as a
Fréchet barycenter of exponent two. On a proper metric space such a minimizer exists.
Every mean lies in the concentric open ball of twice the support radius.
-/

open Metric TopComb

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X]

variable [MeasurableSpace X] [BorelSpace X]

/-- A finite law has a global Karcher mean on every proper metric space. -/
theorem exists_isFrechetBarycenter_two [ProperSpace X] (μ : FiniteProbability X) :
    ∃ y, TauCeti.IsFrechetBarycenter 2 μ.toMeasure y := by
  obtain ⟨y, hy⟩ := exists_karcherMinimizer μ
  exact ⟨y, (isFrechetBarycenter_two_iff μ y).mpr hy⟩

/-- A Karcher mean lies in the concentric open ball of twice the support radius. -/
theorem mem_ball_two_mul_of_isFrechetBarycenter_two {μ : FiniteProbability X} {c y : X} {r : ℝ}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r)
    (hy : TauCeti.IsFrechetBarycenter 2 μ.toMeasure y) : y ∈ ball c (2 * r) :=
  mem_ball_two_mul_of_karcherMinimizer hs ((isFrechetBarycenter_two_iff μ y).mp hy)

end MetricReconstruction
