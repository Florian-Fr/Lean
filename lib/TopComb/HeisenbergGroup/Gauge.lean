module

public import TopComb.HeisenbergGroup.Distance
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The homogeneous gauge of the Heisenberg group: balls and boxes

The gauge of the point `(w, h)` is `max(|w|, √|h|)`. It is homogeneous for the dilations, and it is
comparable with the distance from the identity: `gauge p ≤ d(1, p) ≤ 5 gauge p`. In the coordinates
`(x, y, z)` the closed ball of radius `ε` about `1` contains the box `|x|, |y| ≤ ε / 6`,
`|z| ≤ (ε / 6)²` and is contained in the box `|x|, |y| ≤ ε`, `|z| ≤ ε²`. This is the statement of
the theorem on balls and boxes (Ball–Box theorem) for the Heisenberg group.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 5.4.2, 5.4.3.
-/

@[expose] public section

open Set TauCeti Complex
open scoped Real

namespace TopComb.HeisenbergGroup

namespace Heis

/-- **The homogeneous gauge** `max(|w|, √|h|)` of the point `(w, h)`. -/
noncomputable def gauge (p : Heis) : ℝ := max ‖planar p‖ √|height p|

theorem gauge_nonneg (p : Heis) : 0 ≤ gauge p := (norm_nonneg _).trans (le_max_left _ _)

/-- The gauge is homogeneous for the dilations. -/
theorem gauge_dilation (t : ℝ) (p : Heis) : gauge (dilation t p) = |t| * gauge p := by
  rw [gauge, gauge, planar_dilation, height_dilation, mul_max_of_nonneg _ _ (abs_nonneg t),
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq_eq_abs]

theorem gauge_reflection (p : Heis) : gauge (reflection p) = gauge p := by simp [gauge]

/-- The gauge is at most the distance from the identity. -/
theorem gauge_le_dist_one (p : Heis) : gauge p ≤ dist 1 p := by
  refine max_le (norm_planar_le_dist_one p) (Real.sqrt_le_left dist_nonneg |>.2 ?_)
  have h := two_pi_mul_abs_height_le p
  have hπ := Real.pi_gt_three
  nlinarith [abs_nonneg (height p)]

/-- The distance from the identity is at most `5` times the gauge. -/
theorem dist_one_le_gauge (p : Heis) : dist 1 p ≤ 5 * gauge p := by
  have h1 : ‖planar p‖ ≤ gauge p := le_max_left _ _
  have h2 : √|height p| ≤ gauge p := le_max_right _ _
  have h3 : √π ≤ 2 := by
    rw [Real.sqrt_le_left two_pos.le]
    linarith [Real.pi_lt_four]
  have h4 := dist_one_le_add_sqrt p
  rw [Real.sqrt_mul Real.pi_pos.le] at h4
  have h5 : √π * √|height p| ≤ 2 * gauge p :=
    mul_le_mul h3 h2 (Real.sqrt_nonneg _) two_pos.le
  linarith

/-- **The comparison of the distance with the gauge**, for two points. -/
theorem gauge_le_dist (p q : Heis) : gauge (p⁻¹ * q) ≤ dist p q := by
  rw [dist_eq_dist_one]
  exact gauge_le_dist_one _

theorem dist_le_gauge (p q : Heis) : dist p q ≤ 5 * gauge (p⁻¹ * q) := by
  rw [dist_eq_dist_one]
  exact dist_one_le_gauge _

/-- The box `|x| ≤ ε`, `|y| ≤ ε`, `|z| ≤ ε²` in the coordinates `(x, y, z)`. -/
def box (ε : ℝ) : Set Heis :=
  {p | |(coords p).1| ≤ ε ∧ |(coords p).2.1| ≤ ε ∧ |(coords p).2.2| ≤ ε ^ 2}

/-- **Balls are contained in boxes.** -/
theorem closedBall_one_subset_box (ε : ℝ) : Metric.closedBall 1 ε ⊆ box ε := by
  intro p hp
  rw [Metric.mem_closedBall, dist_comm] at hp
  have h1 : ‖planar p‖ ≤ ε := (norm_planar_le_dist_one p).trans hp
  have h2 : 2 * π * |height p| ≤ ε ^ 2 :=
    (two_pi_mul_abs_height_le p).trans (pow_le_pow_left₀ dist_nonneg hp 2)
  have hx : |(coords p).1| ≤ ‖planar p‖ := abs_re_le_norm (planar p)
  have hy : |(coords p).2.1| ≤ ‖planar p‖ := abs_im_le_norm (planar p)
  refine ⟨hx.trans h1, hy.trans h1, ?_⟩
  have h3 : (coords p).2.2 = height p + (coords p).1 * (coords p).2.1 / 2 := by
    rw [height]
    ring
  have h4 : |(coords p).1 * (coords p).2.1 / 2| ≤ ε ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_two]
    have : |(coords p).1| * |(coords p).2.1| ≤ ε * ε :=
      mul_le_mul (hx.trans h1) (hy.trans h1) (abs_nonneg _) ((norm_nonneg _).trans h1)
    linarith
  have hπ := Real.pi_gt_three
  have h5 : |height p| ≤ ε ^ 2 / 6 := by nlinarith [abs_nonneg (height p)]
  rw [h3]
  exact (abs_add_le _ _).trans (by linarith [sq_nonneg ε])

/-- **Boxes are contained in balls.** -/
theorem box_subset_closedBall_one {ε : ℝ} (hε : 0 ≤ ε) :
    box (ε / 6) ⊆ Metric.closedBall 1 ε := by
  intro p ⟨hx, hy, hz⟩
  rw [Metric.mem_closedBall, dist_comm]
  set δ := ε / 6 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have h1 : ‖planar p‖ ≤ 3 / 2 * δ := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [← normSq_eq_norm_sq, normSq_apply]
    have h2 : (planar p).re * (planar p).re ≤ δ * δ := by
      rw [← abs_mul_abs_self (planar p).re]
      exact mul_le_mul hx hx (abs_nonneg _) hδ0
    have h3 : (planar p).im * (planar p).im ≤ δ * δ := by
      rw [← abs_mul_abs_self (planar p).im]
      exact mul_le_mul hy hy (abs_nonneg _) hδ0
    nlinarith
  have h2 : |height p| ≤ 3 / 2 * δ ^ 2 := by
    have h3 : |(coords p).1 * (coords p).2.1 / 2| ≤ δ ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_two]
      have : |(coords p).1| * |(coords p).2.1| ≤ δ * δ := mul_le_mul hx hy (abs_nonneg _) hδ0
      linarith
    rw [height]
    exact (abs_sub _ _).trans (by linarith)
  have h3 : √(π * |height p|) ≤ 11 / 5 * δ := by
    refine Real.sqrt_le_left (by positivity) |>.2 ?_
    have hπ := Real.pi_lt_d2
    calc π * |height p| ≤ 3.15 * (3 / 2 * δ ^ 2) := by gcongr
      _ ≤ (11 / 5 * δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have h4 := dist_one_le_add_sqrt p
  have h5 : ε = 6 * δ := by rw [hδ]; ring
  linarith

/-- **Balls and boxes** about an arbitrary point: in the coordinates of `p⁻¹ q`. -/
theorem box_subset_closedBall_subset_box (p : Heis) {ε : ℝ} (hε : 0 ≤ ε) :
    (p⁻¹ * ·) ⁻¹' box (ε / 6) ⊆ Metric.closedBall p ε ∧
      Metric.closedBall p ε ⊆ (p⁻¹ * ·) ⁻¹' box ε := by
  have key (q : Heis) : q ∈ Metric.closedBall p ε ↔ p⁻¹ * q ∈ Metric.closedBall 1 ε := by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_comm, dist_eq_dist_one, dist_comm]
  exact ⟨fun q hq => (key q).2 (box_subset_closedBall_one hε hq),
    fun q hq => closedBall_one_subset_box ε ((key q).1 hq)⟩

end Heis

end TopComb.HeisenbergGroup
