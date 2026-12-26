module

public import TopComb.LengthSpaces.HopfRinow
public import TopComb.LengthStructures.Overview

/-!
# Chapter 2, Section 5: shortest paths in locally compact length spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.5, pp. 50–52: compactness
of balls, existence of shortest paths, and the theorem of Hopf, Rinow and Cohn-Vossen.

A shortest path on a set `s ⊆ ℝ`, parametrized by arc length, is
`TopComb.LengthSpaces.IsShortestOn γ s`, and a geodesic is
`TopComb.LengthSpaces.IsLocalGeodesicOn γ s`.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures TopComb.LengthSpaces
open scoped Topology ENNReal

namespace MetricGeometry

section Extended

variable {X : Type*} [EMetricSpace X] [LocallyCompactSpace X] [CompleteSpace X] [IsLengthSpace X]

/-- **Proposition 2.5.22** (p. 50): in a complete locally compact length space, possibly with
infinite distances, the closed balls of finite radius are compact. -/
theorem proposition_2_5_22 (x : X) {r : ℝ≥0∞} (hr : r ≠ ∞) : IsCompact (Metric.closedEBall x r) :=
  isCompact_closedEBall_of_completeSpace x hr

/-- **Theorem 2.5.23** (p. 50): in a complete locally compact length space two points at finite
distance are joined by a curve whose length is their distance. -/
theorem theorem_2_5_23 {x y : X} (h : edist x y ≠ ∞) : ∃ (γ : ℝ → X) (a b : ℝ), a ≤ b ∧
    ContinuousOn γ (Icc a b) ∧ γ a = x ∧ γ b = y ∧ eVariationOn γ (Icc a b) = edist x y := by
  have := isStrictlyIntrinsic_of_completeSpace (X := X)
  obtain ⟨γ, hγ, hlen⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq x y h
  exact ⟨γ, 0, 1, zero_le_one, hγ.continuousOn, hγ.source, hγ.target, hlen⟩

end Extended

/-- **Theorem 2.5.28** (p. 52), Hopf–Rinow–Cohn-Vossen: for a nonempty locally compact length space
`X` with finite distances the following are equivalent. (i) `X` is complete. (ii) The closed balls
of `X` are compact. (iii) Every geodesic `γ : [0, a) → X` extends to a continuous path on `[0, a]`.
(iv) There is a point `p` such that every shortest path `γ : [0, a) → X` with `γ(0) = p` extends to
a continuous path on `[0, a]`. Geodesics and shortest paths are parametrized by arc length, and a
path extends if it has a limit at `a`. -/
theorem theorem_2_5_28 {X : Type*} [MetricSpace X] [IsLengthSpace X] [LocallyCompactSpace X]
    [Nonempty X] :
    List.TFAE [CompleteSpace X, ∀ (x : X) (r : ℝ), IsCompact (Metric.closedBall x r),
      ∀ (a : ℝ) (γ : ℝ → X), 0 < a → IsLocalGeodesicOn γ (Ico 0 a) → ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y),
      ∃ p : X, ∀ (a : ℝ) (γ : ℝ → X), 0 < a → γ 0 = p → IsShortestOn γ (Ico 0 a) →
        ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y)] := by
  have h : ProperSpace X ↔ ∀ (x : X) (r : ℝ), IsCompact (Metric.closedBall x r) :=
    ⟨fun _ => isCompact_closedBall, fun h => ⟨h⟩⟩
  rw [← h]
  exact hopfRinow_cohnVossen

end MetricGeometry
