module

public import ProjectiveCodes.Thickening
public import TopComb.MetricThickening.SphereSmall
public import TopComb.MetricThickening.CircleThickening

@[expose] public section

/-!
# Homotopy types of sphere metric thickenings

Three homotopy types cited in arXiv:2106.14677: `S^d_δ ≃ S^d` for `δ ≤ π/2` (Section 3),
`S¹_δ ≃ S¹` for `δ < 2π/3`, the `k = 0` member of the circle family `S¹_δ ≃ S^{2k+1}` that
Section 2.1 states for `k ≥ 1`, and `S¹_{2π/3} ≃ S³` (Section 8). The spaces use finite
probability laws with support diameter at most the scale and the first Wasserstein metric.
-/

noncomputable section

namespace ProjectiveCodes

open TopComb

/-- Section 3 of arXiv:2106.14677, after Corollary 3.2: `S^d_δ ≃ S^d` for
`0 ≤ δ ≤ π/2`, as cited from Proposition 5.3 of arXiv:1706.04876. -/
theorem sphereThickening_homotopyEquiv_of_le_half_pi (d : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.pi / 2) :
    Nonempty (ContinuousMap.HomotopyEquiv (SphereThickening d δ) (Examples.Sphere d)) :=
  ⟨MetricThickening.geoSphereHomotopyEquiv d hδ0 hδ⟩

/-- The `k = 0` member of the circle family `S¹_δ ≃ S^{2k+1}`,
`2πk/(2k+1) ≤ δ < 2π(k+1)/(2k+3)`, which Section 2.1 of arXiv:2106.14677 states for `k ≥ 1`:
`S¹_δ ≃ S¹` for `0 ≤ δ < 2π/3`, from Section 5 of arXiv:1907.06276. -/
theorem circleThickening_homotopyEquiv_of_lt_two_pi_div_three {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.pi / 3) :
    Nonempty (ContinuousMap.HomotopyEquiv (SphereThickening 1 δ) (Examples.Sphere 1)) :=
  MetricThickening.nonempty_circleHomotopyEquiv hδ0 hδ

/-- Section 8 of arXiv:2106.14677, after Question 8.2: `S¹_{2π/3} ≃ S³`. -/
theorem circleThickening_homotopyEquiv_two_pi_div_three :
    Nonempty (ContinuousMap.HomotopyEquiv
      (SphereThickening 1 (2 * Real.pi / 3)) (Examples.Sphere 3)) :=
  MetricThickening.nonempty_circleCriticalHomotopyEquiv

end ProjectiveCodes
