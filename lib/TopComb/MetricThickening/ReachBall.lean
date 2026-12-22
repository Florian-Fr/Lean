module

public import TopComb.MetricThickening.ReachNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection of a mean in a common ball

For a Euclidean set of reach at least τ, if the second moment about an arbitrary
ambient center is less than τ², the mean is in the open tube and its projection
is within the root mean square distance from that center. This is the estimate
for the Čech retractions of Adams–Mirth, arXiv:1709.02492, Section 4.
-/

@[expose] public section

namespace TopComb.HasReachAtLeast

open Finset Metric

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} {X : Set (E d)} {τ r : ℝ}
    {ι : Type*} {s : Finset ι} {w : ι → ℝ} {x : ι → E d} {z p y : E d}

private theorem weighted_inner (hw1 : ∑ i ∈ s, w i = 1) (hz : ∑ i ∈ s, w i • x i = z)
    (p y : E d) : ∑ i ∈ s, w i * inner ℝ (x i - p) y = inner ℝ (z - p) y := by
  simp only [← real_inner_smul_left, ← sum_inner, smul_sub, sum_sub_distrib, ← sum_smul,
    hw1, hz, one_smul]

/-- Expand the moment at any point, with cross term controlled by the mean. -/
theorem moment_eq (hw1 : ∑ i ∈ s, w i = 1) (hz : ∑ i ∈ s, w i • x i = z)
    (p y : E d) :
    (∑ i ∈ s, w i * dist (x i) p ^ 2) - 2 * inner ℝ (z - p) (y - p) + dist y p ^ 2 =
      ∑ i ∈ s, w i * dist (x i) y ^ 2 := by
  calc
    _ = ∑ i ∈ s, (w i * dist (x i) p ^ 2 - 2 * (w i * inner ℝ (x i - p) (y - p)) +
        w i * dist y p ^ 2) := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, weighted_inner hw1 hz,
        hw1, one_mul]
    _ = ∑ i ∈ s, w i * dist (x i) y ^ 2 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right (x i) y p,
        norm_sub_sq_real (x i - p) (y - p)]
      ring

private theorem secondMoment_lower (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z)
    (hball : ∀ i ∈ s, 2 * τ * inner ℝ (z - p) (x i - p) ≤ dist z p * dist (x i) p ^ 2) :
    2 * τ * dist z p ≤ ∑ i ∈ s, w i * dist (x i) p ^ 2 := by
  rcases (dist_nonneg (x := z) (y := p)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ h).mp
  calc
    _ = 2 * τ * inner ℝ (z - p) (z - p) := by
      rw [real_inner_self_eq_norm_sq, dist_eq_norm]
      ring
    _ = ∑ i ∈ s, 2 * τ * (w i * inner ℝ (x i - p) (z - p)) := by
      rw [← mul_sum, weighted_inner hw1 hz]
    _ ≤ ∑ i ∈ s, dist z p * (w i * dist (x i) p ^ 2) := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [real_inner_comm, mul_left_comm, mul_left_comm (dist z p)]
      exact mul_le_mul_of_nonneg_left (hball i hi) (hw i hi)
    _ = _ := (mul_sum _ _ _).symm

/-- A moment strictly below τ² puts the mean in the tube, even when the center
itself is outside the set. -/
theorem mean_mem_thickening_of_moment_lt (hτ : 0 < τ)
    (hx : ∀ i ∈ s, x i ∈ X) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z) (hm : ∑ i ∈ s, w i * dist (x i) y ^ 2 < τ ^ 2) :
    z ∈ thickening τ X := by
  have h := moment_eq hw1 hz z y
  rw [sub_self, inner_zero_left, mul_zero, sub_zero] at h
  have hlt : ∑ i ∈ s, w i * dist (x i) z ^ 2 < ∑ i ∈ s, w i * τ ^ 2 := by
    rw [← sum_mul, hw1, one_mul]
    linarith only [h, hm, sq_nonneg (dist y z)]
  obtain ⟨i, hi, hi'⟩ := exists_lt_of_sum_lt hlt
  refine mem_thickening_iff.mpr ⟨_, hx i hi, ?_⟩
  rw [dist_comm]
  by_contra! hge
  exact hi'.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hge 2) (hw i hi))

/-- The projection of the weighted mean lies no farther from the center than
the root mean square distance to that center. -/
theorem proj_dist_sq_le_moment (h : HasReachAtLeast X τ) (hτ : 0 < τ)
    (hx : ∀ i ∈ s, x i ∈ X) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z) (hm : ∑ i ∈ s, w i * dist (x i) y ^ 2 < τ ^ 2) :
    dist y (h.proj z) ^ 2 ≤ ∑ i ∈ s, w i * dist (x i) y ^ 2 := by
  have ht := mean_mem_thickening_of_moment_lt hτ hx hw hw1 hz hm
  let p := h.proj z
  have ha : dist z p < τ := h.proj_dist_lt ht
  have hL : 2 * τ * dist z p ≤ ∑ i ∈ s, w i * dist (x i) p ^ 2 :=
    secondMoment_lower hw hw1 hz (fun i hi => h.normal_inequality ht (hx i hi))
  have hcs : inner ℝ (z - p) (y - p) ≤ dist z p * dist y p := by
    rw [dist_eq_norm, dist_eq_norm]
    exact real_inner_le_norm _ _
  have hM : dist y p ^ 2 + 2 * dist z p * (τ - dist y p) ≤
      ∑ i ∈ s, w i * dist (x i) y ^ 2 := by
    linarith only [hcs, hL, moment_eq hw1 hz p y]
  have hb : dist y p < τ := by
    by_contra! hb
    have hn : 0 ≤ (dist y p - τ) * (dist y p + τ - 2 * dist z p) :=
      mul_nonneg (sub_nonneg.mpr hb) (by linarith only [ha, hb])
    linarith only [hn, hm, hM]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hb.le))).trans hM

/-- Below the reach the intrinsic closed ball is exactly the closure of the
open ball. Projecting a nearby point of the segment toward the center gives
the required interior approximation. -/
theorem closure_ball_eq_closedBall (h : HasReachAtLeast X τ) (hr : 0 < r)
    (hrt : r < τ) (a : X) : closure (ball a r) = closedBall a r := by
  apply Set.Subset.antisymm closure_ball_subset_closedBall
  intro b hb
  change dist (b : E d) (a : E d) ≤ r at hb
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min one_pos (div_pos hε (show 0 < 2 * r by positivity)))
  obtain ⟨ht1, htε⟩ := lt_min_iff.mp ht'
  let c (i : Bool) : E d := if i then a else b
  let v (i : Bool) := if i then t else 1 - t
  let u := t • ((a : E d) - (b : E d)) + (b : E d)
  have hc : ∀ i ∈ univ, c i ∈ X := by
    rintro (_ | _) _
    exacts [b.2, a.2]
  have hv : ∀ i ∈ univ, 0 ≤ v i := by
    rintro (_ | _) _
    exacts [sub_nonneg.mpr ht1.le, ht.le]
  have hv1 : ∑ i, v i = 1 := by simp [v]
  have hu : ∑ i, v i • c i = u := by
    simp only [v, c, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, u, sub_smul,
      one_smul, smul_sub]
    abel
  have hmr : ∑ i, v i * dist (c i) (a : E d) ^ 2 < r ^ 2 := by
    simp only [v, c, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, dist_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hb 2)
      (sub_nonneg.mpr ht1.le)).trans_lt (mul_lt_of_lt_one_left (by positivity) (by linarith))
  have hm := hmr.trans ((sq_lt_sq₀ hr.le (hr.trans hrt).le).mpr hrt)
  have huτ := mean_mem_thickening_of_moment_lt (hr.trans hrt) hc hv hv1 hu hm
  refine ⟨⟨h.proj u, h.proj_mem huτ⟩, ?_, ?_⟩
  · change dist (h.proj u) (a : E d) < r
    rw [dist_comm]
    exact (sq_lt_sq₀ dist_nonneg hr.le).mp
      ((h.proj_dist_sq_le_moment (hr.trans hrt) hc hv hv1 hu hm).trans_lt hmr)
  · change dist (b : E d) (h.proj u) < ε
    have hdist : dist u (b : E d) ≤ t * r := by
      rw [dist_eq_norm, show u - (b : E d) = _ from add_sub_cancel_right _ _,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm, dist_comm]
      exact mul_le_mul_of_nonneg_left hb ht.le
    have hp := h.proj_dist_le huτ b.2
    apply (dist_triangle _ u _).trans_lt
    rw [dist_comm (b : E d)]
    linarith only [hdist, hp, (lt_div_iff₀ (by positivity : 0 < 2 * r)).mp htε]

end TopComb.HasReachAtLeast
