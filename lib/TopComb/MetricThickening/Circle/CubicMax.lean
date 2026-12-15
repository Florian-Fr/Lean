module

public import TopComb.MetricThickening.Circle.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Maxima of raked trigonometric polynomials of degree at most 3

A raked homogeneous trigonometric polynomial of degree at most `3` is
`cubicTrig A B C D t = A cos t + B sin t + C cos 3t + D sin 3t` (`rakedPoly_two_eq`,
`rakedPoly_one_eq`). This file determines where such a polynomial attains its maximum `M > 0` when
it attains it at two different points of the circle (`cubicTrig_max_pair`): the two points are at
distance at most `2π/3` on the circle, the polynomial attains `M` at no other point, except when the
distance is exactly `2π/3`, where it also attains `M` at the third vertex of the equilateral
triangle. For degree at most `1` (`C = D = 0`) the maximum is attained at only one point of the
circle.

The proof rotates the two points to `±a`. Since `±a` are maxima, the polynomial and its derivative
take equal values at `a` and `−a`, which forces `B = D = 0`; then the polynomial is a cubic in
`x = cos t`, and `M − p(t) = −4C (x − cos a)² (x + 2 cos a)`. Evaluating at `x = −1` gives
`cos a ≥ 1/2`.
-/

noncomputable section

namespace TopComb.CircleThickening

open Real TopComb.Circle

/-- The trigonometric polynomial `A cos t + B sin t + C cos 3t + D sin 3t`. -/
def cubicTrig (A B C D t : ℝ) : ℝ := A * cos t + B * sin t + C * cos (3 * t) + D * sin (3 * t)

theorem hasDerivAt_cubicTrig (A B C D t : ℝ) :
    HasDerivAt (cubicTrig A B C D)
      (-A * sin t + B * cos t - 3 * C * sin (3 * t) + 3 * D * cos (3 * t)) t := by
  have h3 : HasDerivAt (fun t : ℝ => 3 * t) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have := (((hasDerivAt_cos t).const_mul A).add ((hasDerivAt_sin t).const_mul B)).add
    ((h3.cos.const_mul C).add (h3.sin.const_mul D))
  convert this using 1
  · funext t
    simp only [cubicTrig, Pi.add_apply]
    ring
  · ring

/-- `cubicTrig` is odd for the antipodal map `t ↦ t + π`. -/
theorem cubicTrig_add_pi (A B C D t : ℝ) :
    cubicTrig A B C D (t + π) = -cubicTrig A B C D t := by
  have h : 3 * (t + π) = 3 * t + π + 2 * π := by ring
  simp only [cubicTrig, h, cos_add_two_pi, sin_add_two_pi, cos_add_pi, sin_add_pi]
  ring

/-- `cubicTrig` only depends on the point `t` of the circle. -/
theorem cubicTrig_congr {A B C D s t : ℝ} (h : (s : Real.Angle) = t) :
    cubicTrig A B C D s = cubicTrig A B C D t := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hs : s = t + n * (2 * π) := by linarith
  have h3 : 3 * s = 3 * t + ((3 * n : ℤ) : ℝ) * (2 * π) := by rw [hs]; push_cast; ring
  rw [cubicTrig, cubicTrig, h3, hs, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Rotation: `cubicTrig` at `s + τ` is a `cubicTrig` in `τ`. -/
theorem cubicTrig_add (A B C D s τ : ℝ) :
    cubicTrig A B C D (s + τ) =
      cubicTrig (A * cos s + B * sin s) (B * cos s - A * sin s)
        (C * cos (3 * s) + D * sin (3 * s)) (D * cos (3 * s) - C * sin (3 * s)) τ := by
  simp only [cubicTrig, mul_add, cos_add, sin_add]
  ring

/-- **The symmetric case.** If `p = cubicTrig A B C D` has maximum `M > 0`, attained at `a` and
`−a` with `0 < a < π/2`, then `cos a ≥ 1/2`, `C < 0`, and `p` attains `M` only where
`cos t = cos a`, or `cos t = −1` in the case `cos a = 1/2`. -/
theorem cubicTrig_max_symm {A B C D M a : ℝ} (hM : 0 < M)
    (hle : ∀ t, cubicTrig A B C D t ≤ M) (ha : cubicTrig A B C D a = M)
    (ha' : cubicTrig A B C D (-a) = M) (ha0 : 0 < a) (haπ : a < π / 2) :
    C < 0 ∧ 1 / 2 ≤ cos a ∧
      ∀ t, cubicTrig A B C D t = M → cos t = cos a ∨ (cos a = 1 / 2 ∧ cos t = -1) := by
  set s := sin a with hs_def
  set c := cos a with hc_def
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  have hc : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith, haπ⟩
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq a
  have hmax : ∀ b, cubicTrig A B C D b = M → IsLocalMax (cubicTrig A B C D) b :=
    fun b hb => Filter.Eventually.of_forall fun t => hb ▸ hle t
  have d1 := (hmax a ha).hasDerivAt_eq_zero (hasDerivAt_cubicTrig A B C D a)
  have d2 := (hmax (-a) ha').hasDerivAt_eq_zero (hasDerivAt_cubicTrig A B C D (-a))
  have hneg : 3 * -a = -(3 * a) := by ring
  simp only [hneg, sin_neg, cos_neg, sin_three_mul, cos_three_mul, ← hs_def, ← hc_def] at d1 d2
  simp only [cubicTrig, hneg, sin_neg, cos_neg, sin_three_mul, cos_three_mul, ← hs_def,
    ← hc_def] at ha ha'
  -- The odd part vanishes.
  have hB1 : s * (B + D * (3 - 4 * s ^ 2)) = 0 := by linear_combination (ha - ha') / 2
  have hB2 : c * (B + 3 * D * (4 * c ^ 2 - 3)) = 0 := by linear_combination (d1 + d2) / 2
  replace hB1 := (mul_eq_zero.1 hB1).resolve_left hs.ne'
  replace hB2 := (mul_eq_zero.1 hB2).resolve_left hc.ne'
  have hD : 8 * s ^ 2 * D = 0 := by linear_combination hB1 - hB2 + 12 * D * hsc
  have hD0 : D = 0 := by
    rcases mul_eq_zero.1 hD with h | h
    · nlinarith
    · exact h
  have hB0 : B = 0 := by rw [hD0] at hB1; linarith
  subst hD0 hB0
  -- The even part.
  have hA : s * (A + 3 * C * (3 - 4 * s ^ 2)) = 0 := by linear_combination -d1
  replace hA := (mul_eq_zero.1 hA).resolve_left hs.ne'
  have hA' : A = -3 * C * (4 * c ^ 2 - 1) := by linear_combination hA + 12 * C * hsc
  have hMc : M = -8 * C * c ^ 3 := by rw [hA'] at ha; linear_combination -ha
  have key : ∀ t, M - cubicTrig A 0 C 0 t =
      -4 * C * (cos t - c) ^ 2 * (cos t + 2 * c) := by
    intro t
    simp only [cubicTrig, cos_three_mul, hA', hMc]
    ring
  have hC : C < 0 := by
    by_contra h
    push Not at h
    have : 0 ≤ C * c ^ 3 := mul_nonneg h (by positivity)
    linarith
  have hπ := key π
  rw [cos_pi] at hπ
  have hhalf : 1 / 2 ≤ c := by
    have h1 := hle π
    have h2 : 0 ≤ -4 * C * (-1 - c) ^ 2 * (-1 + 2 * c) := by linarith
    have h3 : 0 < -4 * C * (-1 - c) ^ 2 := by
      have : 0 < (-1 - c) ^ 2 := by nlinarith
      nlinarith
    linarith [(mul_nonneg_iff_of_pos_left h3).1 h2]
  refine ⟨hC, hhalf, fun t ht => ?_⟩
  have h0 : -4 * C * (cos t - c) ^ 2 * (cos t + 2 * c) = 0 := by rw [← key t, ht]; ring
  have h4C : -4 * C ≠ 0 := by linarith
  rcases mul_eq_zero.1 h0 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h h4C
    · left; nlinarith [pow_eq_zero_iff (n := 2) (a := cos t - c) two_ne_zero |>.1 h]
  · right
    have h1 := neg_one_le_cos t
    constructor <;> linarith

theorem angle_coe_eq_add_of_sub_eq {t s u : ℝ} (h : ((t - s : ℝ) : Real.Angle) = u) :
    (t : Real.Angle) = ((s + u : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_add, ← h, ← Real.Angle.coe_add]
  congr 1
  ring

/-- **Two maxima.** Let `p = cubicTrig A B C D` have maximum `M > 0`, attained at `t₁` and at
`t₁ + δ` with `0 < |δ| ≤ π`. Then `C` and `D` are not both zero, `|δ| ≤ 2π/3`, and every point
where `p` attains `M` is `t₁` or `t₁ + δ` modulo `2π`, or else `|δ| = 2π/3` and the point is the
third vertex `t₁ − δ` of the equilateral triangle. -/
theorem cubicTrig_max_pair {A B C D M t₁ δ : ℝ} (hM : 0 < M)
    (hle : ∀ t, cubicTrig A B C D t ≤ M) (h₁ : cubicTrig A B C D t₁ = M)
    (h₂ : cubicTrig A B C D (t₁ + δ) = M) (hδ0 : δ ≠ 0) (hδπ : |δ| ≤ π) :
    ¬(C = 0 ∧ D = 0) ∧ |δ| ≤ 2 * π / 3 ∧
      ∀ t, cubicTrig A B C D t = M →
        (t : Real.Angle) = t₁ ∨ (t : Real.Angle) = (t₁ + δ : ℝ) ∨
          (|δ| = 2 * π / 3 ∧ (t : Real.Angle) = (t₁ - δ : ℝ)) := by
  set a := |δ| / 2 with ha_def
  set s := t₁ + δ / 2 with hs_def
  have e : (s + a = t₁ + δ ∧ s + -a = t₁) ∨ (s + a = t₁ ∧ s + -a = t₁ + δ) := by
    rcases lt_or_gt_of_ne hδ0 with h | h
    · right
      rw [ha_def, abs_of_neg h]
      constructor <;> ring
    · left
      rw [ha_def, abs_of_pos h]
      constructor <;> ring
  have hQa : cubicTrig A B C D (s + a) = M := by
    rcases e with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;> assumption
  have hQa' : cubicTrig A B C D (s + -a) = M := by
    rcases e with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] <;> assumption
  rw [cubicTrig_add] at hQa hQa'
  have hle' : ∀ τ, cubicTrig (A * cos s + B * sin s) (B * cos s - A * sin s)
      (C * cos (3 * s) + D * sin (3 * s)) (D * cos (3 * s) - C * sin (3 * s)) τ ≤ M :=
    fun τ => (cubicTrig_add A B C D s τ) ▸ hle (s + τ)
  have ha0 : 0 < a := by positivity
  have hδlt : |δ| < π := by
    refine lt_of_le_of_ne hδπ fun h => ?_
    rcases (abs_eq pi_pos.le).1 h with h | h
    · subst h
      have := cubicTrig_add_pi A B C D t₁
      linarith
    · subst h
      have := cubicTrig_add_pi A B C D (t₁ + -π)
      rw [show t₁ + -π + π = t₁ by ring] at this
      linarith
  have haπ : a < π / 2 := by rw [ha_def]; linarith
  obtain ⟨hC, hcos, hmax⟩ := cubicTrig_max_symm hM hle' hQa hQa' ha0 haπ
  have hπ3 : a ≤ π / 3 := by
    by_contra h
    push Not at h
    have := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h
    rw [cos_pi_div_three] at this
    linarith
  refine ⟨fun ⟨hC0, hD0⟩ => by simp [hC0, hD0] at hC, by rw [ha_def] at hπ3; linarith,
    fun t ht => ?_⟩
  have hQ : cubicTrig (A * cos s + B * sin s) (B * cos s - A * sin s)
      (C * cos (3 * s) + D * sin (3 * s)) (D * cos (3 * s) - C * sin (3 * s)) (t - s) = M := by
    rw [← cubicTrig_add, show s + (t - s) = t by ring, ht]
  rcases hmax (t - s) hQ with h | ⟨ha3, h⟩
  · rcases Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.1 h with h | h
    · have := angle_coe_eq_add_of_sub_eq h
      rcases e with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at this
      · exact Or.inr (Or.inl this)
      · exact Or.inl this
    · rw [← Real.Angle.coe_neg] at h
      have := angle_coe_eq_add_of_sub_eq h
      rcases e with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at this
      · exact Or.inl this
      · exact Or.inr (Or.inl this)
  · right; right
    have hapi : a = π / 3 := by
      refine injOn_cos ⟨ha0.le, by linarith⟩ ⟨by positivity, by linarith [pi_pos]⟩ ?_
      rw [ha3, cos_pi_div_three]
    have hδ3 : |δ| = 2 * π / 3 := by rw [ha_def] at hapi; linarith
    refine ⟨hδ3, ?_⟩
    rw [← cos_pi] at h
    have hπ' : ((t - s : ℝ) : Real.Angle) = (π : ℝ) := by
      rcases Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.1 h with h | h
      · exact h
      · rw [h, Real.Angle.neg_coe_pi]
    rw [angle_coe_eq_add_of_sub_eq hπ', Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    rcases (abs_eq (by positivity)).1 hδ3 with h | h
    · exact ⟨1, by rw [hs_def, h]; push_cast; ring⟩
    · exact ⟨0, by rw [hs_def, h]; push_cast; ring⟩

end TopComb.CircleThickening
