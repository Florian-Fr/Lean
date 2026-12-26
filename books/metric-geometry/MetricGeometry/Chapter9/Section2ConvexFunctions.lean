module

public import TopComb.HadamardSpaces.Overview
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Chapter 9, Section 2: convex functions

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 326 and 331–333: Lemma 9.2.3 and
9.2.12–9.2.19.

A space with strictly intrinsic metric is a geodesic space (`TauCeti.IsGeodesicSpace`), and a
Hadamard space is a complete CAT(0) space (`TauCeti.IsCATZeroSpace`). Completeness is stated only
where it is used. `IsConstSpeedGeodesicOn c γ s` says that `γ` is a geodesic of constant speed `c`
on the set `s` of parameters, that is, `d(γ u, γ v) = c |u - v|` near every parameter;
`IsLocalGeodesicOn γ s` is the case `c = 1`. Convex functions are given by `IsGeodConvexFun 0 f`,
and `λ`-convex functions by `IsGeodConvexFun (2 * λ) f`; see `definition_9_2_12` and
`definition_9_2_17`.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.NormalBalls TopComb.HadamardSpaces

namespace MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- **Lemma 9.2.3** (p. 326): for two geodesics `α` and `β` of constant speed in a normal ball of a
nonpositively curved space, parametrized on the same interval, `d(α t, β t)` is a convex function of
the parameter. -/
theorem lemma_9_2_3 {p : X} {r : ℝ} (hU : IsNormalBall 0 p r) {a b : ℝ} {α β : ℝ → X} {s : Set ℝ}
    (hs : s.OrdConnected) (hα : IsConstSpeedGeodesicOn a α s) (hβ : IsConstSpeedGeodesicOn b β s)
    (hαU : MapsTo α s (Metric.ball p r)) (hβU : MapsTo β s (Metric.ball p r)) :
    ConvexOn ℝ s fun t => dist (α t) (β t) :=
  convexOn_dist_of_isConvexRegion (isConvexRegion_of_isNormalRegion hU.isNormalRegion) hs hα hβ hαU
    hβU

/-- **Definition 9.2.12** (p. 331): a function on a metric space is convex if its composition with
every geodesic of constant speed on an interval is convex. It is enough to consider the shortest
paths, which is the definition of `IsGeodConvexFun 0 f`. -/
theorem definition_9_2_12 {f : X → ℝ} : IsGeodConvexFun 0 f ↔
    ∀ ⦃c : ℝ⦄ ⦃γ : ℝ → X⦄ ⦃s : Set ℝ⦄, s.OrdConnected → IsConstSpeedGeodesicOn c γ s →
      ConvexOn ℝ s fun t => f (γ t) :=
  isGeodConvexFun_zero_iff_convexOn

/-- **Definition 9.2.12** (p. 331), the criterion in the text: a continuous function on a space with
strictly intrinsic metric is convex if and only if `f z ≤ (f x + f y) / 2` whenever `z` is a
midpoint of `x` and `y`. -/
theorem definition_9_2_12_midpoint [IsGeodesicSpace X] {f : X → ℝ} (hf : Continuous f) :
    IsGeodConvexFun 0 f ↔ ∀ x y z : X, dist x z = dist x y / 2 → dist z y = dist x y / 2 →
      f z ≤ (f x + f y) / 2 := by
  simpa only [zero_div, zero_mul, sub_zero] using
    isGeodConvexFun_iff_midpoint (m := 0) hf.upperSemicontinuous

/-- **Proposition 9.2.13** (p. 331): in a CAT(0) space the distance `d(α t, β t)` of two geodesics
of constant speed is a convex function of the parameter. -/
theorem proposition_9_2_13 [IsCATZeroSpace X] {a b : ℝ} {α β : ℝ → X} {s : Set ℝ}
    (hs : s.OrdConnected) (hα : IsConstSpeedGeodesicOn a α s) (hβ : IsConstSpeedGeodesicOn b β s) :
    ConvexOn ℝ s fun t => dist (α t) (β t) := convexOn_dist_of_isConstSpeedGeodesicOn hs hα hβ

/-- **Corollary 9.2.14** (p. 331): in a CAT(0) space the distance from a point is convex. -/
theorem corollary_9_2_14 [IsCATZeroSpace X] (p : X) : IsGeodConvexFun 0 fun x => dist p x :=
  isGeodConvexFun_dist p

/-- **Corollary 9.2.15** (p. 331): in a CAT(0) space the distance from a convex set is convex. The
space need not be locally compact, and the set need not be closed. -/
theorem corollary_9_2_15 [IsCATZeroSpace X] {Y : Set X} (hY : IsGeodConvex Y) :
    IsGeodConvexFun 0 fun x => Metric.infDist x Y := isGeodConvexFun_infDist hY

/-- **Corollary 9.2.16** (p. 332): in a CAT(0) space the displacement function of an isometry is
convex. The isometry need not be surjective. -/
theorem corollary_9_2_16 [IsCATZeroSpace X] {i : X → X} (hi : Isometry i) :
    IsGeodConvexFun 0 fun x => dist x (i x) := isGeodConvexFun_displacement hi

/-- **Definition 9.2.17** (p. 332): the function `f` is `l`-convex if `t ↦ f (γ t) - l t²` is convex
for every geodesic `γ` with unit speed. This is `IsGeodConvexFun (2 * l) f`. -/
theorem definition_9_2_17 {f : X → ℝ} {l : ℝ} : IsGeodConvexFun (2 * l) f ↔
    ∀ ⦃γ : ℝ → X⦄ ⦃s : Set ℝ⦄, s.OrdConnected → IsLocalGeodesicOn γ s →
      ConvexOn ℝ s fun t => f (γ t) - l * t ^ 2 := by
  rw [isGeodConvexFun_iff_unitSpeed, mul_div_cancel_left₀ l two_ne_zero]

/-- **Proposition 9.2.18** (p. 332): a continuous function on a space with strictly intrinsic metric
is `l`-convex if and only if `f z ≤ (f x + f y) / 2 - (l / 4) d(x, y)²` whenever `z` is a midpoint
of `x` and `y`. -/
theorem proposition_9_2_18 [IsGeodesicSpace X] {f : X → ℝ} (hf : Continuous f) {l : ℝ} :
    IsGeodConvexFun (2 * l) f ↔ ∀ x y z : X, dist x z = dist x y / 2 → dist z y = dist x y / 2 →
      f z ≤ (f x + f y) / 2 - l / 4 * dist x y ^ 2 := by
  rw [isGeodConvexFun_iff_midpoint hf.upperSemicontinuous, show 2 * l / 8 = l / 4 by ring]

/-- **Theorem 9.2.19** (p. 333), part 1: in a CAT(0) space the square of the distance from a point
is `1`-convex. -/
theorem theorem_9_2_19_1 [IsCATZeroSpace X] (p : X) :
    IsGeodConvexFun (2 * 1) fun x => dist p x ^ 2 := by
  rw [mul_one]
  exact isGeodConvexFun_dist_sq p

/-- **Theorem 9.2.19** (p. 333), part 2: let `X` be a complete nonempty space with strictly
intrinsic metric in which the squares of the distances from all points are `1`-convex. Then `X` is a
Hadamard space: it is a CAT(0) space, simply connected, and its curvature is nonpositive. -/
theorem theorem_9_2_19_2 [CompleteSpace X] [Nonempty X] [IsGeodesicSpace X]
    (h : ∀ p : X, IsGeodConvexFun (2 * 1) fun x => dist p x ^ 2) :
    IsCATZeroSpace X ∧ SimplyConnectedSpace X ∧ CurvatureLE 0 X := by
  simp only [mul_one] at h
  have h1 := isCATZeroSpace_iff_dist_sq.2 h
  have := TopComb.contractibleSpace_of_catZero (Classical.arbitrary X)
  exact ⟨h1, inferInstance, inferInstance⟩

end MetricGeometry
