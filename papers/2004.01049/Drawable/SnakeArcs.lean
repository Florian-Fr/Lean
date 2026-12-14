module

public import Drawable.SnakeLengths

/-! # Arcs and segments in coordinates

Linear coordinates along unit directions, the cosines of the multiples of `15°`, and bounds for
the cosine on intervals, used to locate the pieces of the snake of arXiv:2004.01049.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Drawable

/-- The coordinate of a point along the unit direction at angle `ψ`. -/
def coordAt (ψ : ℝ) (x : P) : ℝ := x 0 * Real.cos ψ + x 1 * Real.sin ψ

theorem coordAt_add (ψ : ℝ) (x y : P) : coordAt ψ (x + y) = coordAt ψ x + coordAt ψ y := by
  simp only [coordAt, PiLp.add_apply]
  ring

theorem coordAt_smul (ψ a : ℝ) (x : P) : coordAt ψ (a • x) = a * coordAt ψ x := by
  simp only [coordAt, PiLp.smul_apply, smul_eq_mul]
  ring

theorem coordAt_neg (ψ : ℝ) (x : P) : coordAt ψ (-x) = -coordAt ψ x := by
  simp only [coordAt, PiLp.neg_apply]
  ring

theorem coordAt_pt (ψ a b : ℝ) : coordAt ψ (pt a b) = a * Real.cos ψ + b * Real.sin ψ := rfl

theorem coordAt_angleDirection (ψ φ : ℝ) : coordAt ψ (angleDirection φ) = Real.cos (φ - ψ) := by
  simp only [coordAt, angleDirection, pt_zero, pt_one, Real.cos_sub]

theorem coordAt_zero (x : P) : coordAt 0 x = x 0 := by simp [coordAt]

theorem coordAt_pi_div_two (x : P) : coordAt (π / 2) x = x 1 := by simp [coordAt]

/-! ### Cosines of multiples of `15°` -/

/-- The cosine of `k · 15°`. -/
def cos12 (k : ℕ) : ℝ := Real.cos (k * π / 12)

theorem cos_eq_cos12 {θ : ℝ} (k : ℕ) (m : ℤ) (h : θ = k * π / 12 + m * (2 * π)) :
    Real.cos θ = cos12 k := by
  rw [h, Real.cos_add_int_mul_two_pi, cos12]

theorem cos_pi_div_twelve : Real.cos (π / 12) = (√2 + √2 * √3) / 4 := by
  simpa [angleDirection, pt] using congrArg (· 0) angleDirection_pi_div_twelve

theorem sin_pi_div_twelve : Real.sin (π / 12) = (√2 * √3 - √2) / 4 := by
  simpa [angleDirection, pt] using congrArg (· 1) angleDirection_pi_div_twelve

theorem cos12_le_max {θ : ℝ} {a b : ℝ} (hθ : θ ∈ Icc a b) (ha : 0 ≤ a) (hb : b ≤ 2 * π) :
    Real.cos θ ≤ max (Real.cos a) (Real.cos b) := by
  rcases le_total θ π with h | h
  · exact le_max_of_le_left (Real.cos_le_cos_of_nonneg_of_le_pi ha h hθ.1)
  · refine le_max_of_le_right ?_
    rw [← Real.cos_two_pi_sub θ, ← Real.cos_two_pi_sub b]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [hθ.2])

/-- An upper bound for the cosine on an interval that misses the multiples of `2π`. -/
theorem cos_le_max_cos12 {θ : ℝ} (m : ℤ) {k₁ k₂ : ℕ} (hk : k₂ ≤ 24)
    (h : θ + m * (2 * π) ∈ Icc (k₁ * π / 12) (k₂ * π / 12)) :
    Real.cos θ ≤ max (cos12 k₁) (cos12 k₂) := by
  rw [← Real.cos_add_int_mul_two_pi θ m]
  have hk' : (k₂ : ℝ) ≤ 24 := by exact_mod_cast hk
  exact cos12_le_max h (by positivity) (by nlinarith [Real.pi_pos])

/-- A lower bound for the cosine on an interval that misses the odd multiples of `π`. -/
theorem neg_max_cos12_le_cos {θ : ℝ} (m : ℤ) {k₁ k₂ : ℕ} (hk : k₂ ≤ 24)
    (h : θ + π + m * (2 * π) ∈ Icc (k₁ * π / 12) (k₂ * π / 12)) :
    -max (cos12 k₁) (cos12 k₂) ≤ Real.cos θ := by
  have := cos_le_max_cos12 m hk h
  rw [Real.cos_add_pi] at this
  linarith

theorem cos12_0 : cos12 0 = 1 := by simp [cos12]
theorem cos12_1 : cos12 1 = (√2 + √2 * √3) / 4 := by
  simp [cos12, cos_pi_div_twelve]
theorem cos12_2 : cos12 2 = √3 / 2 := by
  rw [cos12, show ((2 : ℕ) : ℝ) * π / 12 = π / 6 by push_cast; ring, Real.cos_pi_div_six]
theorem cos12_3 : cos12 3 = √2 / 2 := by
  rw [cos12, show ((3 : ℕ) : ℝ) * π / 12 = π / 4 by push_cast; ring, Real.cos_pi_div_four]
theorem cos12_4 : cos12 4 = 1 / 2 := by
  rw [cos12, show ((4 : ℕ) : ℝ) * π / 12 = π / 3 by push_cast; ring, Real.cos_pi_div_three]
theorem cos12_5 : cos12 5 = (√2 * √3 - √2) / 4 := by
  rw [cos12, show ((5 : ℕ) : ℝ) * π / 12 = π / 2 - π / 12 by push_cast; ring,
    Real.cos_pi_div_two_sub, sin_pi_div_twelve]
theorem cos12_6 : cos12 6 = 0 := by
  rw [cos12, show ((6 : ℕ) : ℝ) * π / 12 = π / 2 by push_cast; ring, Real.cos_pi_div_two]
theorem cos12_7 : cos12 7 = -((√2 * √3 - √2) / 4) := by
  rw [cos12, show ((7 : ℕ) : ℝ) * π / 12 = π - 5 * π / 12 by push_cast; ring, Real.cos_pi_sub,
    show (5 : ℝ) * π / 12 = ((5 : ℕ) : ℝ) * π / 12 by push_cast; ring, ← cos12, cos12_5]
theorem cos12_8 : cos12 8 = -(1 / 2) := by
  rw [cos12, show ((8 : ℕ) : ℝ) * π / 12 = π - π / 3 by push_cast; ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
theorem cos12_9 : cos12 9 = -(√2 / 2) := by
  rw [cos12, show ((9 : ℕ) : ℝ) * π / 12 = π - π / 4 by push_cast; ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]
theorem cos12_10 : cos12 10 = -(√3 / 2) := by
  rw [cos12, show ((10 : ℕ) : ℝ) * π / 12 = π - π / 6 by push_cast; ring, Real.cos_pi_sub,
    Real.cos_pi_div_six]
theorem cos12_11 : cos12 11 = -((√2 + √2 * √3) / 4) := by
  rw [cos12, show ((11 : ℕ) : ℝ) * π / 12 = π - π / 12 by push_cast; ring, Real.cos_pi_sub,
    cos_pi_div_twelve]
theorem cos12_12 : cos12 12 = -1 := by
  rw [cos12, show ((12 : ℕ) : ℝ) * π / 12 = π by push_cast; ring, Real.cos_pi]

theorem cos12_sym {k : ℕ} (hk : k ≤ 24) : cos12 k = cos12 (24 - k) := by
  rw [cos12, cos12, ← Real.cos_two_pi_sub]
  congr 1
  push_cast [hk]
  ring

theorem cos12_13 : cos12 13 = -((√2 + √2 * √3) / 4) := by
  rw [cos12_sym (by norm_num), cos12_11]
theorem cos12_14 : cos12 14 = -(√3 / 2) := by rw [cos12_sym (by norm_num), cos12_10]
theorem cos12_15 : cos12 15 = -(√2 / 2) := by rw [cos12_sym (by norm_num), cos12_9]
theorem cos12_16 : cos12 16 = -(1 / 2) := by rw [cos12_sym (by norm_num), cos12_8]
theorem cos12_17 : cos12 17 = -((√2 * √3 - √2) / 4) := by
  rw [cos12_sym (by norm_num), cos12_7]
theorem cos12_18 : cos12 18 = 0 := by rw [cos12_sym (by norm_num), cos12_6]
theorem cos12_19 : cos12 19 = (√2 * √3 - √2) / 4 := by rw [cos12_sym (by norm_num), cos12_5]
theorem cos12_20 : cos12 20 = 1 / 2 := by rw [cos12_sym (by norm_num), cos12_4]
theorem cos12_21 : cos12 21 = √2 / 2 := by rw [cos12_sym (by norm_num), cos12_3]
theorem cos12_22 : cos12 22 = √3 / 2 := by rw [cos12_sym (by norm_num), cos12_2]
theorem cos12_23 : cos12 23 = (√2 + √2 * √3) / 4 := by rw [cos12_sym (by norm_num), cos12_1]
theorem cos12_24 : cos12 24 = 1 := by rw [cos12_sym (by norm_num), cos12_0]

/-! ### Injectivity along a piece -/

theorem eq_of_cos_sub_eq_one {a b : ℝ} (h : Real.cos (a - b) = 1) (h1 : -(2 * π) < a - b)
    (h2 : a - b < 2 * π) : a = b := by
  have := (Real.cos_eq_one_iff_of_lt_of_lt h1 h2).1 h
  linarith

theorem eq_of_angleDirection_eq {a b : ℝ} (h : angleDirection a = angleDirection b)
    (h1 : -(2 * π) < a - b) (h2 : a - b < 2 * π) : a = b := by
  refine eq_of_cos_sub_eq_one ?_ h1 h2
  have := coordAt_angleDirection b a
  rw [h, coordAt_angleDirection, sub_self, Real.cos_zero] at this
  exact this.symm

theorem eq_of_smul_angleDirection_eq {a b θ : ℝ} (h : a • angleDirection θ = b • angleDirection θ) :
    a = b := by
  have := congrArg (coordAt θ) h
  rwa [coordAt_smul, coordAt_smul, coordAt_angleDirection, sub_self, Real.cos_zero, mul_one,
    mul_one] at this

end Drawable
