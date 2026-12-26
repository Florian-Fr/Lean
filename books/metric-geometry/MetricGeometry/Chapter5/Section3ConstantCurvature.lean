module

public import TopComb.HyperbolicPlane.ConstantCurvature

/-!
# Chapter 5, Section 3: curves of constant geodesic curvature

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.3.5, p. 176. The curves
are parametrized by arc length. `IsConstantCurvatureCurve k γ` says that `γ` is twice
continuously differentiable with unit speed and that its geodesic curvature with respect to the
normal on the left is the constant `k`; for `k > 0` the curve turns to the left.
-/

@[expose] public section

open Set TauCeti TauCeti.UpperHalfPlane TopComb TopComb.HyperbolicPlane
open scoped UpperHalfPlane MatrixGroups Topology

noncomputable section

namespace MetricGeometry

variable {k : ℝ} {γ : ℝ → ℍ}

/-- Curvature of circles (p. 176): every circle of radius `r` has the geodesic curvature
`1 / tanh r`, and this tends to `1` as the radius tends to infinity. -/
theorem section_5_3_5_curvature_circle :
    (∀ (c : ℍ) (r : ℝ), 0 < r →
      ∃ γ, IsConstantCurvatureCurve (1 / Real.tanh r) γ ∧ range γ = Metric.sphere c r) ∧
      Filter.Tendsto (fun r : ℝ ↦ 1 / Real.tanh r) Filter.atTop (𝓝 1) := by
  simp only [one_div]
  exact ⟨fun c r hr ↦ exists_isConstantCurvatureCurve_range_eq_sphere c hr,
    tendsto_inv_tanh_atTop⟩

/-- Curvature of horocycles (p. 176): the horizontal line `t ↦ t + i` has the geodesic curvature `1`
with respect to the normal on the left, that is, it bends up, and every curve of constant
geodesic curvature `1` is the image of this line under a motion. -/
theorem section_5_3_5_curvature_horocycle :
    (IsConstantCurvatureCurve 1 fun t ↦ ⟨t + Complex.I, by simp⟩) ∧
      ∀ γ, IsConstantCurvatureCurve 1 γ →
        ∃ g : PSL(2, ℝ), ∀ t, γ t = g • _root_.UpperHalfPlane.mk (t + Complex.I) (by simp) :=
  ⟨isConstantCurvatureCurve_horizontal, fun _ h ↦ h.exists_eq_smul_horizontal⟩

/-- Curves of constant curvature greater than one (p. 176) close up: they are circles. -/
theorem section_5_3_5_curvature_gt_one (h : IsConstantCurvatureCurve k γ) (hk : 1 < |k|) :
    (∃ c r, 0 < r ∧ range γ = Metric.sphere c r) ∧ ∃ P > 0, Function.Periodic γ P := by
  obtain ⟨c, hc, -⟩ := h.exists_range_eq_sphere hk
  exact ⟨⟨c, _, Real.artanh_pos ⟨by positivity, inv_lt_one_of_one_lt₀ hk⟩, hc⟩,
    h.exists_periodic_iff.2 hk⟩

/-- Curves of constant curvature at most one (p. 176) do not close up: they have no double
points. -/
theorem section_5_3_5_curvature_le_one (h : IsConstantCurvatureCurve k γ) (hk : |k| ≤ 1) :
    Function.Injective γ :=
  h.injective hk

/-- Curves of constant curvature less than one (p. 176) stay at a constant distance from a line,
and they drive away: the point at time `t` has the distance `artanh |k|` from the point at time
`√(1 - k²) t` of a geodesic line. -/
theorem section_5_3_5_curvature_lt_one (h : IsConstantCurvatureCurve k γ) (hk : |k| < 1) :
    ∃ g : PSL(2, ℝ), ∀ t, dist (γ t) (geodesicLine g (√(1 - k ^ 2) * t)) = Real.artanh |k| ∧
      Metric.infDist (γ t) (range (geodesicLine g)) = Real.artanh |k| :=
  h.exists_dist_geodesicLine_eq hk

/-- The curves of geodesic curvature zero are the geodesic lines (p. 176). -/
theorem section_5_3_5_curvature_zero :
    IsConstantCurvatureCurve 0 γ ↔ ∃ g : PSL(2, ℝ), γ = geodesicLine g :=
  isConstantCurvatureCurve_zero_iff

end MetricGeometry
