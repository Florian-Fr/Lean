module

public import TopComb.BallBox.Dimension
public import TopComb.BallBox.HigherDepth
public import TopComb.BallBox.LinearCoordinates
public import TopComb.CarnotCaratheodory.Overview
import all TopComb.CarnotCaratheodory.Overview
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The ball-box theorem: overview

This module imports the ball-box theorem for sub-Riemannian metrics of step two. The source is
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 5.4.2.

Let `V i` be finitely many vector fields of class `C²` near a point `a` of an `n`-dimensional space
`E`, and let `H` be the span of the vectors `V i a`. The hypothesis `IsStepTwoAt V a` says that the
vectors `V i a` and `[V i, V j](a)` span `E`.

## Flows and brackets

* `IsFlowNear`, `exists_isFlowNear`: flows near a point.
* `IsFlowNear.expansion`: `φᵗ(x) = x + t V(x) + (t²/2) V'(a) V(a) + o(t²)`, uniformly for `x` near
  `a`.
* `IsFlowNear.quadrilateral`, `IsFlowNear.tendsto_quadrilateral`,
  `IsFlowNear.hasDerivWithinAt_quadrilateral`: the Lie bracket describes the end point of a
  quadrilateral of integral curves.

## The ball-box theorem

* `flagBox H a r`: the points `x` with `‖x - a‖ ≤ r` and `dist(x - a, H) ≤ r²`.
* `exists_flagBox_subset_controlDistance`, `exists_flagBox_subset_horizontalDistance`: small balls
  about `a` lie between two boxes; `exists_flagBox_subset` for any length `F(x, v)` that is
  comparable with the control norm.
* `exists_le_pathEDist_le`: the distance from `a` to `x` lies between two positive multiples of
  `max(‖x - a‖, √dist(x - a, H))`.
* `exists_pathEDist_le_sqrt`: the distance of any two points `x`, `y` near `a` is at most
  `C √‖y - x‖`.
* `exists_mem_flagBox_of_pathEDist_lt`: the lower estimate holds without a condition on brackets.

## Dimension

* `dimH_controlStructure`, `dimH_horizontalStructure`: if the rank of the distribution is `m` at
  each point, then the Hausdorff dimension is `m + 2 (n - m)`.
* `dimH_eq_of_measure_closedEBall`: the dimension from the measure of small balls.

## Several brackets

* `depthPlane k` is the distribution `ker (dz - xᵏ dy)`: `not_eventually_box_subset`,
  `le_dimH_depth`. For `k ≥ 2` the theorem on boxes needs other exponents, and for `k ≥ 4` the
  dimension is larger than `4`.

## Example

`grushin_ball_box`: in the Grushin plane, with the fields `(1, 0)` and `(0, x)`, the ball of radius
`r` about the origin is comparable with the rectangle `|x| ≤ r`, `|y| ≤ r²`. At this point the rank
of the fields is smaller than at the points with `x ≠ 0`.
-/

public section

open Set Filter VectorField TopComb.LengthStructures TopComb.CarnotCaratheodory
open scoped Topology ENNReal

namespace TopComb.BallBox

/-- The fields of the Grushin plane are bracket generating of step two at the origin. -/
theorem isStepTwoAt_grushinField : IsStepTwoAt grushinField 0 := by
  have hb : lieBracket ℝ (grushinField 0) (grushinField 1) 0 = (0, 1) := by
    have h0 : HasFDerivAt (grushinField 0) (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 := hasFDerivAt_const _ _
    have h1 : HasFDerivAt (grushinField 1)
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 :=
      (hasFDerivAt_const (0 : ℝ) _).prodMk hasFDerivAt_fst
    rw [lieBracket, h0.fderiv, h1.fderiv]
    simp [grushinField]
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = w.1 • grushinField 0 0 +
      w.2 • lieBracket ℝ (grushinField 0) (grushinField 1) 0 := by
    rw [hb]
    simp [grushinField]
  rw [hw]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl 0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (0, 1), rfl⟩))

/-- The boxes at the origin of the Grushin plane. -/
theorem mem_flagBox_grushin {r : ℝ} {p : ℝ × ℝ} :
    p ∈ flagBox (Submodule.span ℝ (range fun i => grushinField i 0)) 0 r ↔
      (|p.1| ≤ r ∧ |p.2| ≤ r) ∧ |p.2| ≤ r ^ 2 := by
  have hH (h : ℝ × ℝ) : h ∈ Submodule.span ℝ (range fun i => grushinField i 0) ↔ h.2 = 0 := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      simp [Fin.sum_univ_two, grushinField]
    · intro h0
      exact ⟨![h.1, 0], by ext <;> simp [Fin.sum_univ_two, grushinField, h0]⟩
  have hd : Metric.infDist p (Submodule.span ℝ (range fun i => grushinField i 0) : Set (ℝ × ℝ)) =
      |p.2| := by
    refine le_antisymm ?_ ((Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun h hh => ?_)
    · refine (Metric.infDist_le_dist_of_mem ((hH (p.1, 0)).2 rfl)).trans_eq ?_
      simp [Prod.dist_eq]
    · have h1 : h.2 = 0 := (hH h).1 hh
      rw [Prod.dist_eq]
      refine le_max_of_le_right ?_
      simp [h1]
  rw [mem_flagBox, sub_zero, hd, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]

/-- **Example: the Grushin plane.** Small balls about the origin for the Carnot–Carathéodory
distance of the fields `(1, 0)` and `(0, x)` lie between two rectangles `|x| ≤ c r`, `|y| ≤ (c r)²`.
-/
theorem grushin_ball_box : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    {p : ℝ × ℝ | |p.1| ≤ c * r ∧ |p.2| ≤ (c * r) ^ 2} ⊆
      Subtype.val '' {p | controlDistance grushinField univ ⟨0, mem_univ 0⟩ p < .ofReal r} ∧
    Subtype.val '' {p | controlDistance grushinField univ ⟨0, mem_univ 0⟩ p ≤ .ofReal r} ⊆
      {p : ℝ × ℝ | |p.1| ≤ C * r ∧ |p.2| ≤ (C * r) ^ 2} := by
  obtain ⟨c, C, hc, hcC, h⟩ := exists_flagBox_subset_controlDistance (Ω := univ) (a := (0 : ℝ × ℝ))
    univ_mem (fun i => (contDiff_grushinField i).contDiffAt) isStepTwoAt_grushinField
  refine ⟨c, C, hc, hcC, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < c⁻¹ by positivity))] with r h1 (hr : 0 < r) (hrc : r < c⁻¹)
  have hcr : c * r ≤ 1 := by
    calc c * r ≤ c * c⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hc.ne'
  constructor
  · intro p hp
    have hcr0 : 0 < c * r := by positivity
    exact h1.1 (mem_flagBox_grushin.2 ⟨⟨hp.1, hp.2.trans (by nlinarith)⟩, hp.2⟩)
  · intro p hp
    have h2 := mem_flagBox_grushin.1 (h1.2 hp)
    exact ⟨h2.1.1, h2.2⟩

end TopComb.BallBox
