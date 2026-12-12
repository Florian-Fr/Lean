module

public import TopComb.MetricThickening.Metric
public import TopComb.MetricThickening.Mass

@[expose] public section

/-!
# Closed support tests on metric thickenings

The Wasserstein mass estimate restricts to thickenings, and supports avoiding
an open ball form a closed subset.
-/

noncomputable section

namespace TopComb.MetricThickening

variable {X : Type*} [MetricSpace X] {δ : ℝ}

theorem exists_mem_support_dist_lt {μ ν : MetricThickening X δ} {y : X} {ε : ℝ}
    (h : dist μ ν < μ.weights y * ε) : ∃ z ∈ ν.weights.support, dist y z < ε :=
  FiniteProbability.exists_mem_support_dist_lt h

theorem isClosed_support_avoid_ball (x : X) (ε : ℝ) :
    IsClosed {μ : MetricThickening X δ | ∀ y ∈ μ.weights.support, ε ≤ dist y x} :=
  (FiniteProbability.isClosed_support_avoid_ball x ε).preimage
    isometry_toFiniteProbability.continuous

end TopComb.MetricThickening
