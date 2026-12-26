module

public import TopComb.MetricAngles.Overview

/-!
# Chapter 3, Section 6: angles and directions of curves

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 97–100: 3.6.27–3.6.29, 3.6.36,
3.6.37, 3.6.39, 3.6.40 and the space of directions.

`HasAngle γ η θ` says that the angle between two curves with `γ 0 = η 0` exists and equals `θ`
(Definition 3.6.26), and `upperAngle γ η` is the upper angle (Definition 3.6.32). A curve is a
function on `ℝ`, and only its values at small nonnegative parameters are used. A shortest path is a
curve with `IsShortestOn γ (Icc 0 a)`, that is, `d(γ s, γ t) = |s - t|` for `s, t ∈ [0, a]`. The
paths of Proposition 3.6.27 lie in a Euclidean plane `V`, an inner product space of dimension two.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricAngles
open scoped Topology

namespace MetricGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {α β : ℝ → V}

/-- **Proposition 3.6.27 (1)** (p. 97): if two paths with the same starting point have one-sided
derivatives `v ≠ 0` and `w ≠ 0` at `0`, then their angle exists and is the angle between `v` and
`w`. The parameter need not be arc length, and the dimension is arbitrary. -/
theorem proposition_3_6_27_1 {v w : V} (h0 : α 0 = β 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hα : HasDerivWithinAt α v (Ici 0) 0) (hβ : HasDerivWithinAt β w (Ici 0) 0) :
    HasAngle α β (InnerProductGeometry.angle v w) := hasAngle_of_hasDerivWithinAt h0 hv hw hα hβ

/-- **Proposition 3.6.27 (2)** (p. 97), with tangent directions in place of derivatives: the angle
between two paths in the plane, which do not return to their starting point, exists if and only if
the unit vectors from the starting point to the points of each path converge. -/
theorem proposition_3_6_27_2 (hV : Module.finrank ℝ V = 2) {ε : ℝ} (hε : 0 < ε) (h0 : α 0 = β 0)
    (hα : ContinuousOn α (Ioo 0 ε)) (hβ : ContinuousOn β (Ioo 0 ε))
    (hα' : ∀ t ∈ Ioo 0 ε, α t ≠ α 0) (hβ' : ∀ t ∈ Ioo 0 ε, β t ≠ β 0) :
    (∃ θ, HasAngle α β θ) ↔
      (∃ u, Tendsto (fun t => ‖α t - α 0‖⁻¹ • (α t - α 0)) (𝓝[>] 0) (𝓝 u)) ∧
        ∃ u, Tendsto (fun t => ‖β t - β 0‖⁻¹ • (β t - β 0)) (𝓝[>] 0) (𝓝 u) :=
  exists_hasAngle_iff hV hε h0 hα hβ hα' hβ'

/-- **Proposition 3.6.27 (2)** (p. 97) for paths with `|α t - α 0| / t → 1`: the angle exists if and
only if both paths are differentiable at `0`. -/
theorem proposition_3_6_27_2_differentiable (hV : Module.finrank ℝ V = 2) {ε : ℝ} (hε : 0 < ε)
    (h0 : α 0 = β 0) (hα : ContinuousOn α (Ioo 0 ε)) (hβ : ContinuousOn β (Ioo 0 ε))
    (hα' : Tendsto (fun t => ‖α t - α 0‖ / t) (𝓝[>] 0) (𝓝 1))
    (hβ' : Tendsto (fun t => ‖β t - β 0‖ / t) (𝓝[>] 0) (𝓝 1)) :
    (∃ θ, HasAngle α β θ) ↔ DifferentiableWithinAt ℝ α (Ici 0) 0 ∧
      DifferentiableWithinAt ℝ β (Ici 0) 0 :=
  exists_hasAngle_iff_differentiableWithinAt hV hε h0 hα hβ hα' hβ'

/-- **Proposition 3.6.27 (2)** (p. 97): the parametrization by arc length alone does not suffice for
the statement with derivatives. There is a path in the plane with unit speed on `[0, 1]` that forms
the angle zero with itself and is not differentiable at `0`. -/
theorem proposition_3_6_27_2_counterexample : ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
    HasUnitSpeedOn γ (Icc 0 1) ∧ HasAngle γ γ 0 ∧ ¬ DifferentiableWithinAt ℝ γ (Ici 0) 0 := by
  have hv : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  exact ⟨_, hasUnitSpeedOn_zigzag hv, hasAngle_zigzag hv, not_differentiableWithinAt_zigzag hv⟩

/-- **Exercise 3.6.29** (p. 97): a normed space is Euclidean, or it contains two rays from the
origin whose angle does not exist. The dimension is arbitrary. -/
theorem exercise_3_6_29 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Nonempty (InnerProductSpace ℝ V) ∨ ∃ v w : V, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ¬ ∃ θ, HasAngle (fun t : ℝ => t • v) (fun t : ℝ => t • w) θ :=
  nonempty_innerProductSpace_or_exists_ray

variable {X : Type*} [PseudoMetricSpace X] {γ₁ γ₂ γ₃ γ : ℝ → X}

/-- **Exercise 3.6.36 and Proposition 3.6.37 (1)** (p. 100): the triangle inequality for the upper
angles of three curves with a common starting point. The curve `γ₃` is continuous near `0` and does
not stay at its starting point; the other curves are continuous at `0`. -/
theorem proposition_3_6_37_1 (h₁ : Tendsto γ₁ (𝓝[>] 0) (𝓝 (γ₁ 0)))
    (h₂ : Tendsto γ₂ (𝓝[>] 0) (𝓝 (γ₂ 0))) {ε : ℝ} (hε : 0 < ε) (h₃ : ContinuousOn γ₃ (Icc 0 ε))
    (h₃' : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (γ₃ 0) (γ₃ t)) (h₁₃ : γ₁ 0 = γ₃ 0) (h₂₃ : γ₂ 0 = γ₃ 0) :
    upperAngle γ₁ γ₂ ≤ upperAngle γ₂ γ₃ + upperAngle γ₁ γ₃ := by
  rw [add_comm, upperAngle_comm γ₂]
  exact upperAngle_triangle h₁ h₂ hε h₃ h₃' h₁₃ h₂₃.symm

/-- **Exercise 3.6.36 and Proposition 3.6.37 (2)** (p. 100), for upper angles: if the angle between
`γ₂` and `γ₃` is zero, then `γ₂` and `γ₃` have the same upper angle with `γ₁`. -/
theorem proposition_3_6_37_2 {ε : ℝ} (hε : 0 < ε) (h₁ : Tendsto γ₁ (𝓝[>] 0) (𝓝 (γ₁ 0)))
    (h₂ : ContinuousOn γ₂ (Icc 0 ε)) (h₂' : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (γ₂ 0) (γ₂ t))
    (h₃ : ContinuousOn γ₃ (Icc 0 ε)) (h₃' : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (γ₃ 0) (γ₃ t))
    (h₁₃ : γ₁ 0 = γ₃ 0) (h₂₃ : γ₂ 0 = γ₃ 0) (h : HasAngle γ₂ γ₃ 0) :
    upperAngle γ₁ γ₂ = upperAngle γ₁ γ₃ := by
  rw [upperAngle_comm γ₁, upperAngle_comm γ₁]
  exact upperAngle_eq_of_upperAngle_eq_zero hε h₂ h₂' h₃ h₃' h₁ h₂₃ h₁₃.symm h.upperAngle_eq

/-- **Proposition 3.6.37 (2)** (p. 100): the angle between `γ₁` and `γ₂` need not exist. In the
plane with the maximum norm there are three shortest paths such that the angle between `γ₁` and `γ₃`
is `π`, the angle between `γ₂` and `γ₃` is zero, and the angle between `γ₁` and `γ₂` does not
exist. -/
theorem proposition_3_6_37_2_counterexample : ∃ γ₁ γ₂ γ₃ : ℝ → ℝ × ℝ,
    γ₁ 0 = 0 ∧ γ₂ 0 = 0 ∧ γ₃ 0 = 0 ∧ IsShortestOn γ₁ (Icc 0 (1 / 2)) ∧
      IsShortestOn γ₂ (Icc 0 (1 / 2)) ∧ IsShortestOn γ₃ (Icc 0 (1 / 2)) ∧
        HasAngle γ₁ γ₃ π ∧ HasAngle γ₂ γ₃ 0 ∧ ¬ ∃ θ, HasAngle γ₁ γ₂ θ :=
  ⟨PlaneOfThreePaths.a, PlaneOfThreePaths.b, PlaneOfThreePaths.c,
    by simp [PlaneOfThreePaths.a], by simp [PlaneOfThreePaths.b], by simp [PlaneOfThreePaths.c],
    PlaneOfThreePaths.isShortestOn_a.mono (subset_univ _), PlaneOfThreePaths.isShortestOn_b,
    PlaneOfThreePaths.isShortestOn_c.mono (subset_univ _), PlaneOfThreePaths.hasAngle_a_c,
    PlaneOfThreePaths.hasAngle_b_c, fun ⟨θ, h⟩ => PlaneOfThreePaths.not_hasAngle_a_b θ h⟩

/-- **Definition 3.6.39** (p. 100), curves with a direction: the curve is continuous near `0`,
leaves its starting point, and the angle with itself exists. -/
theorem definition_3_6_39_hasDirection : HasDirection γ ↔ (∃ ε > 0, ContinuousOn γ (Icc 0 ε)) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (γ 0) (γ t)) ∧ ∃ θ, HasAngle γ γ θ :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Definition 3.6.39** (p. 100), curves with the same direction: the angle exists and is zero if
and only if the upper angle is zero. -/
theorem definition_3_6_39_same_direction : HasAngle γ₁ γ₂ 0 ↔ upperAngle γ₁ γ₂ = 0 :=
  hasAngle_zero_iff

/-- **Exercise 3.6.40 (i)** (p. 100): the logarithmic spiral `t e^{i log t}` is a continuous curve
in the plane whose angle with itself does not exist. -/
theorem exercise_3_6_40_i : ∃ γ : ℝ → ℂ, Continuous γ ∧ (∀ t, ‖γ t‖ = |t|) ∧
    ¬ ∃ θ, HasAngle γ γ θ :=
  ⟨logarithmicSpiral, continuous_logarithmicSpiral, norm_logarithmicSpiral,
    fun ⟨θ, h⟩ => not_hasAngle_logarithmicSpiral θ h⟩

/-- **Exercise 3.6.40 (ii)** (p. 100): the angle between a curve and itself is zero if it exists. -/
theorem exercise_3_6_40_ii {θ : ℝ} (h : HasAngle γ γ θ) : θ = 0 := h.self_eq_zero

/-- **Exercise 3.6.40 (iii)** (p. 100): a geodesic has a direction, and the angle with itself is
zero. -/
theorem exercise_3_6_40_iii {a : ℝ} (ha : 0 < a) (h : IsLocalGeodesicOn γ (Icc 0 a)) :
    HasDirection γ ∧ HasAngle γ γ 0 := ⟨h.hasDirection ha, (h.hasDirection ha).hasAngle_self⟩

/-- **The directions of curves** (p. 100): to have the same direction is an equivalence relation for
the curves with a direction at `p`. -/
theorem equivalence_same_direction (p : X) :
    Equivalence fun γ η : DirectedCurve p => HasAngle γ.toFun η.toFun 0 where
  refl γ := γ.hasDirection.hasAngle_self
  symm {γ η} h := by
    rw [hasAngle_zero_iff] at h ⊢
    rwa [upperAngle_comm]
  trans {γ η σ} h h' := hasAngle_zero_trans γ.hasDirection η.hasDirection σ.hasDirection
    (γ.source.trans η.source.symm) (η.source.trans σ.source.symm) h h'

/-- **The metric on the directions of curves** (p. 100): the upper angle is a metric on the set of
the classes of curves with the same direction. -/
theorem metric_curveDirection (p : X) : ∃ _ : MetricSpace (CurveDirection p),
    ∀ γ η : DirectedCurve p, dist (SeparationQuotient.mk γ : CurveDirection p)
      (SeparationQuotient.mk η) = upperAngle γ.toFun η.toFun :=
  ⟨inferInstance, fun γ η => (SeparationQuotient.dist_mk γ η).trans (DirectedCurve.dist_eq γ η)⟩

/-- **The space of directions** (p. 100): the completion of the space of the directions of shortest
paths. In a space of curvature at most `κ` or at least `κ` the angles between shortest paths exist,
and they are the distances of their directions; the directions of shortest paths are dense. -/
theorem spaceOfDirections {κ : ℝ} (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (p : X) :
    CompleteSpace (SpaceOfDirections p) ∧
      DenseRange (direction : ShortestFrom p → SpaceOfDirections p) ∧
        ∀ γ η : ShortestFrom p, HasAngle γ.toFun η.toFun (dist (direction γ) (direction η)) := by
  refine ⟨inferInstance, denseRange_direction, fun γ η => ?_⟩
  rcases hκ with hκ | hκ
  · exact hasAngle_dist_direction_of_curvatureLE κ γ η
  · exact hasAngle_dist_direction_of_curvatureGE κ γ η

end MetricGeometry
