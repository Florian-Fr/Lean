module

public import TopComb.MetricAngles.Overview

/-!
# Chapter 4, Section 3: semicontinuity of angles

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 119: Theorem 4.3.11.

A shortest path from `a` to `b` is a geodesic segment `γ : [0, 1] → X` with
`d(γ s, γ t) = |s - t| d(a, b)` (`TauCeti.IsGeodesicSegment`). The paths converge pointwise along
any filter; for sequences of shortest paths with convergent end points this is uniform convergence.
The curvature bound `κ` is an arbitrary real number; the book has `κ = 0`. The angles are written as
upper angles, which are the angles under a curvature bound (`angle_exists_of_curvature_bound`).
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricAngles
open scoped Topology

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]
  {γ η : ι → ℝ → X} {γ₀ η₀ : ℝ → X} {a b c : ι → X} {a₀ b₀ c₀ : X}

/-- In a space of curvature at most `κ` or at least `κ` the angle between two shortest paths with a
common starting point exists, and it is the upper angle. -/
theorem angle_exists_of_curvature_bound (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) {σ τ : ℝ → X}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hσ : IsShortestOn σ (Icc 0 r))
    (hτ : IsShortestOn τ (Icc 0 s)) (h0 : σ 0 = τ 0) : HasAngle σ τ (upperAngle σ τ) := by
  rcases hκ with hκ | hκ
  · obtain ⟨θ, h⟩ := CurvatureLE.exists_hasAngle (κ := κ) hr hs hσ hτ h0
    rwa [h.upperAngle_eq]
  · obtain ⟨θ, h⟩ := CurvatureGE.exists_hasAngle (κ := κ) hr hs hσ hτ h0
    rwa [h.upperAngle_eq]

/-- **Theorem 4.3.11** (p. 119), curvature bounded above: if the shortest paths `[aᵢ bᵢ]` and
`[aᵢ cᵢ]` converge to shortest paths `[a b]` and `[a c]`, then `lim sup ∠ bᵢ aᵢ cᵢ ≤ ∠ b a c`. -/
theorem theorem_4_3_11 [CurvatureLE κ X] (hγ : ∀ᶠ i in l, IsGeodesicSegment (γ i) (a i) (b i))
    (hη : ∀ᶠ i in l, IsGeodesicSegment (η i) (a i) (c i)) (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀)
    (hγl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) :
    limsup (fun i => upperAngle (γ i) (η i)) l ≤ upperAngle γ₀ η₀ :=
  limsup_upperAngle_segment_le_of_curvatureLE κ hγ hη ha hb hc hab hac hγl hηl

/-- **Theorem 4.3.11** (p. 119), curvature bounded below: if the shortest paths `[aᵢ bᵢ]` and
`[aᵢ cᵢ]` converge to shortest paths `[a b]` and `[a c]`, then `∠ b a c ≤ lim inf ∠ bᵢ aᵢ cᵢ`. -/
theorem theorem_4_3_11_lower [CurvatureGE κ X]
    (hγ : ∀ᶠ i in l, IsGeodesicSegment (γ i) (a i) (b i))
    (hη : ∀ᶠ i in l, IsGeodesicSegment (η i) (a i) (c i)) (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀)
    (hγl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) :
    upperAngle γ₀ η₀ ≤ liminf (fun i => upperAngle (γ i) (η i)) l :=
  le_liminf_upperAngle_segment_of_curvatureGE κ hγ hη ha hb hc hab hac hγl hηl

/-- In Theorem 4.3.11 the limits `γ₀` of the shortest paths `[aᵢ bᵢ]` are shortest paths `[a b]`. -/
theorem theorem_4_3_11_limit (hγ : ∀ᶠ i in l, IsGeodesicSegment (γ i) (a i) (b i))
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hγl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t))) :
    IsGeodesicSegment γ₀ a₀ b₀ := isGeodesicSegment_of_tendsto hγ ha hb hγl

end MetricGeometry
