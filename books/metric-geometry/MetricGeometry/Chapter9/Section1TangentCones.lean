module

public import TopComb.TangentCones.Overview

/-!
# Chapter 9, Section 1: spaces of directions and tangent cones

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 9.1.8, pp. 319–324:
Exercise 9.1.35, Definition 9.1.38, Lemma 9.1.39, Remarks 9.1.40 and 9.1.43, Theorem 9.1.44,
Corollary 9.1.45, Proposition 9.1.46 and Theorem 9.1.48.

The space of directions `Σ_p` is `SpaceOfDirections p`, the completion of the set of directions of
shortest paths from `p`. The tangent cone `K_p` is `TangentCone p`, the Euclidean cone over it, with
the origin `apex`. The logarithmic map is `logMap p`, and `expMap p U` is its inverse on `U`. The
pointed space `(C, o)` is the Gromov-Hausdorff tangent cone at `p` if `IsTangentCone p o`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones.KCone
open TopComb.MetricAngles TopComb.NormalBalls TopComb.PointedConvergence TopComb.TangentCones
open TopComb.MetricGluing TopComb.LengthStructures
open scoped Topology NNReal

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-! ### Spaces of directions -/

/-- **Exercise 9.1.35** (p. 319): in a geodesically complete, locally compact space with curvature
bounded above the spaces of directions are compact. -/
theorem exercise_9_1_35 [IsGeodesicallyComplete X] [LocallyCompactSpace X]
    [CurvatureBoundedAbove X] (p : X) : CompactSpace (SpaceOfDirections p) :=
  compactSpace_spaceOfDirections p

/-- **Definition 9.1.38** (p. 319): a metric is locally intrinsic if every point has a neighbourhood
on which the restriction of the metric is intrinsic. -/
theorem definition_9_1_38 : IsLocallyIntrinsic X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, IsLengthSpace U := Iff.rfl

/-- **Lemma 9.1.39** (p. 320): if the curvature is bounded above, the angle is a locally intrinsic
metric on the space of directions. -/
theorem lemma_9_1_39 [CurvatureBoundedAbove X] (p : X) :
    IsLocallyIntrinsic (SpaceOfDirections p) :=
  isLocallyIntrinsic_spaceOfDirections p

/-- **Lemma 9.1.39** (p. 320), addition: on every ball of radius `r < π / 2` in the space of
directions the metric is intrinsic. -/
theorem lemma_9_1_39_balls [CurvatureBoundedAbove X] {p : X} (ξ : SpaceOfDirections p) {r : ℝ}
    (hr : r < π / 2) : IsLengthSpace (ball ξ r) :=
  have := isGeodesicSpace_ball_spaceOfDirections ξ hr.le
  inferInstance

/-! ### The two notions of a tangent cone -/

/-- **Remark 9.1.40** (p. 321), the obstacle: if in a locally compact space the cone over the space
of directions is the Gromov-Hausdorff tangent cone, then the space of directions is compact. -/
theorem remark_9_1_40 [LocallyCompactSpace X] {p : X}
    (h : IsTangentCone p (apex : TangentCone p)) : CompactSpace (SpaceOfDirections p) :=
  compactSpace_spaceOfDirections_of_isTangentCone h

/-! ### The logarithmic map and the exponential map -/

/-- **The logarithmic map** (p. 322): for `x` in a ball of radius less than `π / (2 √κ)` about `p`
with curvature at most `κ`, `0 ≤ κ`, the point `logMap p x` is on the direction of the shortest path
from `p` to `x`, at the distance `|px|` from the origin. -/
theorem section_9_1_8_logMap {p x : X} {ρ : ℝ} (h : IsCATOn κ (closedBall p ρ)) (hκ : 0 ≤ κ)
    (hρ : 0 < ρ) (hρ' : √κ * ρ < π / 2) (hx : x ∈ closedBall p ρ) {γ : ShortestFrom p}
    (hγ : IsShortestTo γ x) : logMap p x = mk 0 (dist p x) (direction γ) :=
  h.logMap_eq hκ hρ hρ' hx hγ

/-- **The logarithmic map is continuous and Lipschitz** (p. 322): if the curvature is bounded above,
then for every `δ > 0` it is Lipschitz with the constant `1 + δ` on a ball about `p`. -/
theorem section_9_1_8_lipschitz [CurvatureBoundedAbove X] (p : X) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ r > 0, ContinuousOn (logMap p) (closedBall p r) ∧
      LipschitzOnWith (1 + δ) (logMap p) (closedBall p r) :=
  let ⟨r, hr, h⟩ := CurvatureBoundedAbove.exists_lipschitzOnWith_logMap p hδ
  ⟨r, hr, h.continuousOn, h⟩

/-- **For nonpositive curvature the logarithmic map is nonexpanding** (p. 322). -/
theorem section_9_1_8_nonexpanding [CurvatureLE 0 X] (p : X) :
    ∃ r > 0, ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
      dist (logMap p x) (logMap p y) ≤ dist x y := by
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_isCATOn (κ := 0) p
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  exact ⟨r, hr, fun x hx y hy => (h.mono hrU).dist_logMap_le_of_nonpos le_rfl hx hy⟩

/-- **The domain of the exponential map** (p. 322): if `X` is geodesically complete and locally
compact with curvature bounded above, the logarithmic map sends all small balls about `p` onto the
balls about the origin, so that the exponential map is defined near the origin. -/
theorem section_9_1_8_expMap [IsGeodesicallyComplete X] [LocallyCompactSpace X]
    [CurvatureBoundedAbove X] (p : X) : ∃ R > 0, ∀ r ≤ R,
      SurjOn (logMap p) (closedBall p r) (closedBall (apex : TangentCone p) r) :=
  let ⟨_, R, h⟩ := exists_isRadialBall p
  ⟨R, h.pos, fun _ hr => h.surjOn_logMap hr⟩

/-- **Remark 9.1.43** (p. 322): if the curvature is bounded below, the exponential map is defined
and Lipschitz on the image of a ball about `p`, where it is the inverse of the logarithmic map; the
constant is `1 + δ` with any `δ > 0`. -/
theorem remark_9_1_43 (κ : ℝ) [CurvatureGE κ X] (p : X) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ r > 0, InjOn (logMap p) (closedBall p r) ∧
      LeftInvOn (expMap p (closedBall p r)) (logMap p) (closedBall p r) ∧
      LipschitzOnWith (1 + δ) (expMap p (closedBall p r)) (logMap p '' closedBall p r) :=
  CurvatureGE.exists_lipschitzOnWith_expMap κ p hδ

/-! ### Curvature bounds -/

/-- **Theorem 9.1.44** (p. 322): if the curvature of `X` is bounded above, the tangent cone is a
length space of nonpositive curvature. -/
theorem theorem_9_1_44 [CurvatureBoundedAbove X] (p : X) :
    IsLengthSpace (TangentCone p) ∧ CurvatureLE 0 (TangentCone p) :=
  have := isCATZeroSpace_tangentCone p
  ⟨inferInstance, inferInstance⟩

/-- **Theorem 9.1.44** (p. 322) in the large: the comparison holds for all triangles in the tangent
cone, and any two points are joined by a shortest path. -/
theorem theorem_9_1_44_global [CurvatureBoundedAbove X] (p : X) :
    IsCATSpace 0 (TangentCone p) ∧ IsGeodesicSpace (TangentCone p) :=
  have := isCATZeroSpace_tangentCone p
  ⟨inferInstance, inferInstance⟩

/-- **Corollary 9.1.45** (p. 323): if the curvature of `X` is bounded above, the space of directions
has curvature at most `1`. -/
theorem corollary_9_1_45 [CurvatureBoundedAbove X] (p : X) :
    CurvatureLE 1 (SpaceOfDirections p) :=
  have := isCATSpace_spaceOfDirections p
  inferInstance

/-- **Corollary 9.1.45** (p. 323) in the large: the comparison holds for all triangles of perimeter
less than `2π` in the space of directions. -/
theorem corollary_9_1_45_global [CurvatureBoundedAbove X] (p : X) :
    IsCATSpace 1 (SpaceOfDirections p) :=
  isCATSpace_spaceOfDirections p

/-- **Corollary 9.1.45** (p. 323) for the length metric that is induced by the angle: it is finite
exactly on the connected components, and every component has curvature at most `1` in the large. -/
theorem corollary_9_1_45_intrinsic [CurvatureBoundedAbove X] (p : X) :
    (∀ ξ ζ : SpaceOfDirections p, intrinsicEDist ξ ζ ≠ ⊤ ↔ ζ ∈ connectedComponent ξ) ∧
      ∀ ξ : IntrinsicSpace (SpaceOfDirections p), IsCATSpace 1 (finiteComponent ξ) :=
  ⟨intrinsicEDist_spaceOfDirections_ne_top_iff, isCATSpace_intrinsicSpace_spaceOfDirections⟩

/-! ### Geodesically complete spaces -/

variable [IsGeodesicallyComplete X] [LocallyCompactSpace X] [CurvatureBoundedAbove X] (p : X)

/-- **Proposition 9.1.46** (p. 323): in a geodesically complete, locally compact space with
curvature bounded above the space of directions at every point is compact. -/
theorem proposition_9_1_46 : CompactSpace (SpaceOfDirections p) :=
  compactSpace_spaceOfDirections p

/-- **Proposition 9.1.46** (p. 323), from the proof: every point of the space of directions is the
direction of a shortest path. -/
theorem proposition_9_1_46_surjective :
    Function.Surjective (direction : ShortestFrom p → SpaceOfDirections p) :=
  surjective_direction p

/-- **Theorem 9.1.48** (p. 323): in a geodesically complete, locally compact space with curvature
bounded above the Gromov-Hausdorff tangent cone at every point exists and is the tangent cone
`K_p`. -/
theorem theorem_9_1_48 : IsTangentCone p (apex : TangentCone p) :=
  isTangentCone_apex p

/-- **Theorem 9.1.48** (p. 323), uniqueness: every complete Gromov-Hausdorff tangent cone at `p` is
isometric to `K_p` by a map that preserves the origins. -/
theorem theorem_9_1_48_unique {C : Type*} [MetricSpace C] [CompleteSpace C] {o : C}
    (h : IsTangentCone p o) : PointedIsometric (apex : TangentCone p) o :=
  have := compactSpace_spaceOfDirections p
  have : ProperSpace (TangentCone p) := properSpace_iff.2 inferInstance
  (isTangentCone_apex p).pointedIsometric h

end MetricGeometry
