module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared angles in spherical midpoint comparison

The function `x ↦ cos (√x)` is convex on `[0, π²]`. Thus an upper bound for the
average of the cosines of two angles gives a lower bound for the average of
their squares. In hinge comparison the two tangential terms have opposite
signs for the two rays from a midpoint.
-/

@[expose] public section

open Set Real

namespace TopComb.Jung

private theorem mul_cos_le_sin {x : ℝ} (hx : x ∈ Icc (0 : ℝ) π) :
    x * cos x ≤ sin x := by
  have hd (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ sin u - u * cos u) (t * sin t) t := by
    apply ((hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t))).congr_deriv
    ring
  have hmono : MonotoneOn (fun u : ℝ ↦ sin u - u * cos u) (Icc (0 : ℝ) π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact mul_nonneg ht.1.le (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le)
  have h := hmono (left_mem_Icc.mpr pi_pos.le) hx hx.1
  simpa [sub_nonneg] using h

private theorem antitoneOn_sin_div : AntitoneOn (fun t : ℝ ↦ sin t / t) (Ioc 0 π) := by
  have hd {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun u : ℝ ↦ sin u / u) ((cos t * t - sin t) / t ^ 2) t := by
    simpa only [mul_one] using (hasDerivAt_sin t).fun_div (hasDerivAt_id' t) ht.ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    (fun t ht ↦ (hd ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd (interior_subset ht).1).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  obtain ⟨ht₀, htπ⟩ := (interior_subset ht : t ∈ Ioc 0 π)
  rw [(hd ht₀).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (by simpa only [mul_comm] using mul_cos_le_sin ⟨ht₀.le, htπ⟩))
    (sq_nonneg _)

/-- The cosine of the square root is convex on the squared angular interval. -/
theorem convexOn_cos_sqrt : ConvexOn ℝ (Icc (0 : ℝ) (π ^ 2)) (fun t ↦ cos (√t)) := by
  have hd {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun u : ℝ ↦ cos (√u)) (-(sin (√t) / √t) / 2) t := by
    apply ((hasDerivAt_cos (√t)).comp t (hasDerivAt_sqrt ht.ne')).congr_deriv
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul, neg_mul]
    ring
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (continuous_cos.comp continuous_sqrt).continuousOn ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (hd ht.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd hx.1).deriv, (hd hy.1).deriv]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine neg_le_neg (antitoneOn_sin_div ?_ ?_ (sqrt_le_sqrt hxy))
    · exact ⟨sqrt_pos.mpr hx.1, ((sqrt_lt' pi_pos).mpr hx.2).le⟩
    · exact ⟨sqrt_pos.mpr hy.1, ((sqrt_lt' pi_pos).mpr hy.2).le⟩

/-- If the average of two cosines is strictly smaller than the cosine of an angle, the average
of their squared angles is strictly larger than its square. -/
theorem sq_lt_add_sq_div_two_of_cos_add_lt {a b c : ℝ}
    (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π) (hc : c ∈ Icc 0 π)
    (hcos : cos a + cos b < 2 * cos c) : c ^ 2 < (a ^ 2 + b ^ 2) / 2 := by
  have ha₂ : a ^ 2 ∈ Icc (0 : ℝ) (π ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ ha.1 ha.2 2⟩
  have hb₂ : b ^ 2 ∈ Icc (0 : ℝ) (π ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ hb.1 hb.2 2⟩
  have hjensen := convexOn_cos_sqrt.2 ha₂ hb₂
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, sqrt_sq ha.1, sqrt_sq hb.1] at hjensen
  rw [show 1 / 2 * a ^ 2 + 1 / 2 * b ^ 2 = (a ^ 2 + b ^ 2) / 2 by ring] at hjensen
  by_contra! h
  have hroot := sqrt_le_sqrt h
  rw [sqrt_sq hc.1] at hroot
  have hrev := cos_le_cos_of_nonneg_of_le_pi (sqrt_nonneg _) hc.2 hroot
  linarith only [hjensen, hcos, hrev]

end TopComb.Jung
