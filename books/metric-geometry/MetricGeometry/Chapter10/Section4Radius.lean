module

public import TopComb.AlexandrovRegularPoints.Overview

/-!
# Chapter 10, Section 4: the radius of a space

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 10.4.5, p. 366.

The radius of `X` is `metricRadius X`, the infimum of the numbers `r ≥ 0` such that `X` is a closed
ball of radius `r`. The sphere `S^n` is the unit sphere of `ℝⁿ⁺¹` with the angular metric,
`AngSphere (EuclideanSpace ℝ (Fin (n + 1)))`.
-/

@[expose] public section

open Real Set Metric TopComb.AlexandrovSpaces TopComb.AlexandrovRegularPoints
open TopComb.Discontinuity

namespace MetricGeometry

/-- **Exercise 10.4.5** (p. 366), the definition: in a nonempty compact space the radius is the
smallest number `r ≥ 0` such that the space is the closed ball of radius `r` about some point. -/
theorem exercise_10_4_5_radius (X : Type*) [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] :
    IsLeast {r | 0 ≤ r ∧ ∃ p : X, closedBall p r = univ} (metricRadius X) :=
  ⟨⟨metricRadius_nonneg, exists_closedBall_metricRadius_eq_univ⟩,
    fun _ ⟨_, _, hp⟩ => metricRadius_le fun q => mem_closedBall'.1 (hp ▸ mem_univ q)⟩

/-- **Exercise 10.4.5 (1)** (p. 366): the radius of a nonempty bounded metric space is at least half
of the diameter and at most the diameter. -/
theorem exercise_10_4_5_1 (X : Type*) [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X] :
    1 / 2 * diam (univ : Set X) ≤ metricRadius X ∧ metricRadius X ≤ diam (univ : Set X) :=
  ⟨by linarith [diam_le_two_mul_metricRadius (X := X)], metricRadius_le_diam⟩

/-- **Exercise 10.4.5 (2)** (p. 366): an `n`-dimensional Alexandrov space of curvature at least `1`
with radius `π` is isometric to `S^n`. -/
theorem exercise_10_4_5_2 {X : Type*} [MetricSpace X] [IsAlexandrov 1 X] {n : ℕ}
    (hn : dimH (univ : Set X) = n) (hr : metricRadius X = π) :
    Nonempty (X ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) :=
  nonempty_isometryEquiv_of_metricRadius_eq_pi hn hr

end MetricGeometry
