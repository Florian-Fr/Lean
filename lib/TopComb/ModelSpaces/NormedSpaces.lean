module

public import TopComb.MetricAngles.NormedSpaces
public import TopComb.LengthSpaces.ModelSpaces
public import TopComb.LengthSpaces.AngleBounds
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Curvature bounds of normed spaces

* `parallelogram_of_curvatureLE`, `parallelogram_of_curvatureGE`: the norm of a real normed space
  that has curvature at most `κ`, or at least `κ`, for some real number `κ`, satisfies the
  parallelogram law. `curvatureLE_iff_nonempty_innerProductSpace` and
  `curvatureGE_iff_nonempty_innerProductSpace`: **a normed space has a curvature bound if and only
  if it is a Euclidean space.**
* `not_curvatureLE_taxicab`, `not_curvatureGE_taxicab`: the plane with the norm `|x| + |y|` has no
  curvature bound (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example
  4.1.5, for all `κ`).
* `IsCATOn.two_mul_dist_midpoints_le`: in a triangle `a b c` of a CAT(0) region the midpoints `d` of
  `[a, b]` and `e` of `[b, c]` satisfy `2 * dist d e ≤ dist a c`.
  `CurvatureLE.exists_nhds_two_mul_dist_midpoints_le` is the local form.
* `two_mul_dist_midpoints_eq`: in a strictly convex normed space the two numbers are equal.
  `exists_midpointInequality_not_curvatureLE`: the inequality for the midpoints does not imply
  nonpositive curvature (Exercise 4.1.12 of the same book). The example is the plane with the norm
  `√(x ^ 2 + y ^ 2) + |x|`.
-/

public section

open Real Set TauCeti TopComb.LengthSpaces

namespace TopComb.ModelSpaces

/-! ### Curvature bounds and the parallelogram law -/

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem isShortestOn_ray {v : V} (hv : ‖v‖ = 1) (s : Set ℝ) :
    IsShortestOn (fun t : ℝ => t • v) s := fun t _ u _ => by
  rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]

/-- A normed space of curvature at most `κ`, for some real number `κ`, satisfies the parallelogram
law. -/
theorem parallelogram_of_curvatureLE (κ : ℝ) [CurvatureLE κ V] (v w : V) :
    ‖v + w‖ * ‖v + w‖ + ‖v - w‖ * ‖v - w‖ = 2 * (‖v‖ * ‖v‖ + ‖w‖ * ‖w‖) :=
  MetricAngles.parallelogram_of_forall_hasAngle (fun _ _ hv hw =>
    CurvatureLE.exists_hasAngle (κ := κ) one_pos one_pos (isShortestOn_ray hv _)
      (isShortestOn_ray hw _) (by simp)) v w

/-- A normed space of curvature at least `κ`, for some real number `κ`, satisfies the parallelogram
law. -/
theorem parallelogram_of_curvatureGE (κ : ℝ) [CurvatureGE κ V] (v w : V) :
    ‖v + w‖ * ‖v + w‖ + ‖v - w‖ * ‖v - w‖ = 2 * (‖v‖ * ‖v‖ + ‖w‖ * ‖w‖) :=
  MetricAngles.parallelogram_of_forall_hasAngle (fun _ _ hv hw =>
    CurvatureGE.exists_hasAngle (κ := κ) one_pos one_pos (isShortestOn_ray hv _)
      (isShortestOn_ray hw _) (by simp)) v w

/-- **Normed spaces of curvature at most `κ`**, `κ ≥ 0`, are the Euclidean spaces. -/
theorem curvatureLE_iff_nonempty_innerProductSpace {κ : ℝ} (hκ : 0 ≤ κ) :
    CurvatureLE κ V ↔ Nonempty (InnerProductSpace ℝ V) := by
  refine ⟨fun _ => ⟨InnerProductSpace.ofNorm ℝ (parallelogram_of_curvatureLE κ)⟩, fun ⟨h⟩ => ?_⟩
  have : CurvatureLE 0 V := inferInstance
  exact CurvatureLE.mono_curvature hκ

/-- **Normed spaces of curvature at least `κ`**, `κ ≤ 0`, are the Euclidean spaces. -/
theorem curvatureGE_iff_nonempty_innerProductSpace {κ : ℝ} (hκ : κ ≤ 0) :
    CurvatureGE κ V ↔ Nonempty (InnerProductSpace ℝ V) := by
  refine ⟨fun _ => ⟨InnerProductSpace.ofNorm ℝ (parallelogram_of_curvatureGE κ)⟩, fun ⟨h⟩ => ?_⟩
  have : CurvatureGE 0 V := inferInstance
  exact CurvatureGE.anti_curvature hκ

end Normed

/-! ### The norm `|x| + |y|` -/

private theorem taxicab_not_parallelogram :
    ¬∀ v w : WithLp 1 (ℝ × ℝ),
      ‖v + w‖ * ‖v + w‖ + ‖v - w‖ * ‖v - w‖ = 2 * (‖v‖ * ‖v‖ + ‖w‖ * ‖w‖) := by
  intro h
  have := h (WithLp.toLp 1 (1, 0)) (WithLp.toLp 1 (0, 1))
  simp only [WithLp.prod_norm_eq_of_L1, WithLp.add_fst, WithLp.add_snd, WithLp.sub_fst,
    WithLp.sub_snd] at this
  norm_num at this

/-- The plane with the norm `|x| + |y|` does not have curvature at most `κ` for any `κ`. -/
theorem not_curvatureLE_taxicab (κ : ℝ) : ¬CurvatureLE κ (WithLp 1 (ℝ × ℝ)) :=
  fun _ => taxicab_not_parallelogram (parallelogram_of_curvatureLE κ)

/-- The plane with the norm `|x| + |y|` does not have curvature at least `κ` for any `κ`. -/
theorem not_curvatureGE_taxicab (κ : ℝ) : ¬CurvatureGE κ (WithLp 1 (ℝ × ℝ)) :=
  fun _ => taxicab_not_parallelogram (parallelogram_of_curvatureGE κ)

/-! ### Midpoints of two sides -/

section Midpoints

variable {X : Type*} [PseudoMetricSpace X] {U : Set X}

/-- The inequality of the median in a CAT(0) region. -/
private theorem dist_sq_midpoint_le (hU : IsCATOn 0 U) {x y z m : X} (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (h₁ : dist x m = dist x y / 2) (h₂ : dist m y = dist x y / 2) :
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hm : dist x m + dist m y = dist x y := by rw [h₁, h₂]; ring
  have hp : √(0 : ℝ) * (dist x y + dist y z + dist z x) < 2 * π := by
    rw [sqrt_zero, zero_mul]; positivity
  have h3 := hU.dist_le hx hy hz hm hp
  have h4 := (isModelTriangle_dist_add hm hp).stewart dist_nonneg dist_nonneg
  have h5 := pow_le_pow_left₀ dist_nonneg h3 2
  rw [hm, h₁, h₂] at h4
  rw [h₁, h₂] at h5
  simp only [curvatureSine_zero_left, hav_zero_left] at h4
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · have h6 : dist z m ≤ dist z x := by
      have := dist_triangle z x m
      rw [h₁, ← h0, zero_div, add_zero] at this
      exact this
    have h7 : dist z m ≤ dist z y := by
      have := dist_triangle z y m
      rw [dist_comm y m, h₂, ← h0, zero_div, add_zero] at this
      exact this
    have h8 := pow_le_pow_left₀ dist_nonneg h6 2
    have h9 := pow_le_pow_left₀ dist_nonneg h7 2
    rw [← h0]
    linarith
  · refine h5.trans (le_of_eq ?_)
    refine mul_left_cancel₀ h0.ne' ?_
    linear_combination 4 * h4

/-- **The midpoints of two sides of a triangle in a CAT(0) region**: twice their distance is at
most the third side. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.two_mul_dist_midpoints_le (hU : IsCATOn 0 U)
    {a b c d e : X} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (h₁ : dist a d = dist a b / 2) (h₂ : dist d b = dist a b / 2) (h₃ : dist b e = dist b c / 2)
    (h₄ : dist e c = dist b c / 2) : 2 * dist d e ≤ dist a c := by
  have k1 := dist_sq_midpoint_le hU ha hb hc h₁ h₂
  have k2 := dist_sq_midpoint_le hU hb hc hd h₃ h₄
  rw [h₂, dist_comm d c] at k2
  rw [dist_comm c a, dist_comm c b] at k1
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  nlinarith

/-- In a space of nonpositive curvature every point has a neighbourhood in which the midpoints `d`,
`e` of two sides `[a, b]`, `[b, c]` of a triangle satisfy `2 * dist d e ≤ dist a c`. -/
theorem _root_.TopComb.LengthSpaces.CurvatureLE.exists_nhds_two_mul_dist_midpoints_le
    [CurvatureLE 0 X] (p : X) : ∃ U ∈ nhds p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d e : X,
      dist a d = dist a b / 2 → dist d b = dist a b / 2 → dist b e = dist b c / 2 →
      dist e c = dist b c / 2 → 2 * dist d e ≤ dist a c := by
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_isCATOn (κ := 0) p
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball p (r / 2), Metric.ball_mem_nhds p (half_pos hr),
    fun a ha b hb c hc d e h₁ h₂ h₃ h₄ => ?_⟩
  have hsub : Metric.ball p (r / 2) ⊆ U := (Metric.ball_subset_ball (by linarith)).trans hrU
  refine h.two_mul_dist_midpoints_le (hsub ha) (hsub hb) (hsub hc) (hrU ?_) h₁ h₂ h₃ h₄
  rw [Metric.mem_ball] at *
  have k1 := dist_triangle_right a b p
  have k2 := dist_triangle d a p
  rw [dist_comm d a, h₁] at k2
  linarith

end Midpoints

/-- In a strictly convex normed space the midpoints `d` of `[a, b]` and `e` of `[b, c]` satisfy
`2 * dist d e = dist a c`. -/
theorem two_mul_dist_midpoints_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] {a b c d e : V} (h₁ : dist a d = dist a b / 2)
    (h₂ : dist d b = dist a b / 2) (h₃ : dist b e = dist b c / 2) (h₄ : dist e c = dist b c / 2) :
    2 * dist d e = dist a c := by
  have hd : d = midpoint ℝ a b := eq_midpoint_of_dist_eq_half h₁ h₂
  have he : e = midpoint ℝ b c := eq_midpoint_of_dist_eq_half h₃ h₄
  rw [hd, he, midpoint_comm a b, dist_eq_norm, midpoint_eq_smul_add, midpoint_eq_smul_add,
    ← smul_sub, add_sub_add_left_eq_sub, norm_smul, dist_eq_norm]
  norm_num
  ring

/-! ### A strictly convex norm that is not Euclidean -/

/-- The map `z ↦ (z, Re z)` into the space with the norm `‖z‖ + |t|`. -/
private noncomputable def graphRe : ℂ →ₗ[ℝ] WithLp 1 (ℂ × ℝ) where
  toFun z := WithLp.toLp 1 (z, z.re)
  map_add' _ _ := rfl
  map_smul' r z := WithLp.ofLp_injective 1 (Prod.ext rfl (by simp))

/-- **The inequality for the midpoints of two sides does not imply nonpositive curvature**: there is
a normed plane, with a strictly convex norm, in which `2 * dist d e = dist a c` for all triangles
and the midpoints `d` of `[a, b]` and `e` of `[b, c]`, and which does not have curvature at most `κ`
for any `κ`. -/
theorem exists_midpointInequality_not_curvatureLE :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V), StrictConvexSpace ℝ V ∧
      (∀ a b c d e : V, dist a d = dist a b / 2 → dist d b = dist a b / 2 →
        dist b e = dist b c / 2 → dist e c = dist b c / 2 → 2 * dist d e = dist a c) ∧
      ∀ κ : ℝ, ¬CurvatureLE κ V := by
  have hn (z : ℂ) : ‖graphRe z‖ = ‖z‖ + |z.re| := WithLp.prod_norm_eq_of_L1 _
  have hs : StrictConvexSpace ℝ (LinearMap.range graphRe) := by
    refine StrictConvexSpace.of_norm_add ?_
    rintro ⟨_, z, rfl⟩ ⟨_, w, rfl⟩ hz hw hzw
    replace hz : ‖graphRe z‖ = 1 := hz
    replace hw : ‖graphRe w‖ = 1 := hw
    replace hzw : ‖graphRe (z + w)‖ = 2 := by rw [map_add]; exact hzw
    rw [hn] at hz hw hzw
    have h1 := norm_add_le z w
    have h2 := abs_add_le z.re w.re
    rw [Complex.add_re] at hzw
    have h3 : SameRay ℝ z w := sameRay_iff_norm_add.2 (by linarith)
    exact h3.map graphRe.rangeRestrict
  refine ⟨LinearMap.range graphRe, inferInstance, inferInstance, hs,
    fun a b c d e h₁ h₂ h₃ h₄ => two_mul_dist_midpoints_eq h₁ h₂ h₃ h₄, fun κ hκ => ?_⟩
  have := parallelogram_of_curvatureLE κ (graphRe.rangeRestrict 1)
    (graphRe.rangeRestrict Complex.I)
  rw [← map_add, ← map_sub] at this
  have hr (z : ℂ) : ‖graphRe.rangeRestrict z‖ = ‖z‖ + |z.re| := hn z
  rw [hr, hr, hr, hr] at this
  have e1 : ‖(1 : ℂ) + Complex.I‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  have e2 : ‖(1 : ℂ) - Complex.I‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  rw [e1, e2] at this
  norm_num at this
  nlinarith [mul_self_sqrt (zero_le_two (α := ℝ)), sqrt_nonneg 2]

end TopComb.ModelSpaces
