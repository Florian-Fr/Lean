module

public import Drawable.SnakeArcs

/-! # Linear bounds on the pieces of the snake

For each of the fourteen pieces of the first half of the unit snake of arXiv:2004.01049 and a few
directions `ψ` (multiples of `15°`), an upper or lower bound for the coordinate `coordAt ψ` along
the piece. Two pieces that are not consecutive and lie on opposite sides of a line with such a
direction share no point.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Drawable

/-- `linarith` with five-decimal bounds for `√2`, `√3` and `√6`. -/
macro "sqrt_linarith" : tactic =>
  `(tactic| linarith [sqrt_two_gt', sqrt_two_lt', sqrt_three_gt', sqrt_three_lt', sqrt_six_gt',
    sqrt_six_lt'])

theorem snakeK_eq : snakeK = 2 + √3 := rfl

theorem snakeE_eq : snakeE = 3 * √2 + √2 * √3 - 2 - √3 := rfl

theorem snakeUnit_on0_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1)) :
    coordAt (π / 4) (snakeUnit t) ≤ (-0.187) := by
  have hlen : snakeT 1 = snakeT 0 + 2 * √3 := snakeT_succ 0
  have hC : Real.cos (π - π / 4) = cos12 9 := cos_eq_cos12 9 (0) (by push_cast; ring)
  have hρ : (2 - √3) ≤ snakeK - t := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : cos12 9 ≤ 0 := by
    rw [cos12_9]; sqrt_linarith
  have h1 := mul_le_mul_of_nonpos_right hρ hC0
  have h2 : (2 - √3) * cos12 9 =
      (-√2 + (1 / 2) * (√2 * √3)) := by
    rw [cos12_9]; sqrt_ring
  rw [snakeUnit_on0 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on0_coordAt75_le {t : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1)) :
    coordAt (5 * π / 12) (snakeUnit t) ≤ (-0.067) := by
  have hlen : snakeT 1 = snakeT 0 + 2 * √3 := snakeT_succ 0
  have hC : Real.cos (π - 5 * π / 12) = cos12 7 := cos_eq_cos12 7 (0) (by push_cast; ring)
  have hρ : (2 - √3) ≤ snakeK - t := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : cos12 7 ≤ 0 := by
    rw [cos12_7]; sqrt_linarith
  have h1 := mul_le_mul_of_nonpos_right hρ hC0
  have h2 : (2 - √3) * cos12 7 =
      ((5 / 4) * √2 - (3 / 4) * (√2 * √3)) := by
    rw [cos12_7]; sqrt_ring
  rw [snakeUnit_on0 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on1_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2)) :
    coordAt (π / 4) (snakeUnit t) ≤ 0.261 := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 2 = snakeT 1 + π / 6 := snakeT_succ 1
  have hpc : coordAt (π / 4) (pt (√3 - 2) 1) =
      (-(1 / 2) * √2 + (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := -(π / 2) + (t - snakeT 1) - π / 4) (1)
    (k₁ := 15) (k₂ := 17) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 15) (cos12 17) ≤ -0.25881 :=
    max_le (by rw [cos12_15]; sqrt_linarith) (by rw [cos12_17]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on1 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on1_coordAt75_le {t : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2)) :
    coordAt (5 * π / 12) (snakeUnit t) ≤ 0.191 := by
  have hcψ : Real.cos (5 * π / 12) = cos12 5 := cos_eq_cos12 5 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 12) = cos12 23 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 23 (-1) (by push_cast; ring)
  have hlen : snakeT 2 = snakeT 1 + π / 6 := snakeT_succ 1
  have hpc : coordAt (5 * π / 12) (pt (√3 - 2) 1) =
      ((3 / 2) * √2 - (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_5, cos12_23]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := -(π / 2) + (t - snakeT 1) - 5 * π / 12) (1)
    (k₁ := 13) (k₂ := 15) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 13) (cos12 15) ≤ -0.70710 :=
    max_le (by rw [cos12_13]; sqrt_linarith) (by rw [cos12_15]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on1 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on2_coordAt0_le {t : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3)) :
    coordAt (0) (snakeUnit t) ≤ 3.234 := by
  have hlen : snakeT 3 = snakeT 2 + 2 * √3 := snakeT_succ 2
  have hC : Real.cos (π / 6 - 0) = cos12 2 := cos_eq_cos12 2 (0) (by push_cast; ring)
  have hρ : 2 - √3 + (t - snakeT 2) ≤ (2 + √3) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 2 := by
    rw [cos12_2]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 + √3) * cos12 2 =
      ((3 / 2) + √3) := by
    rw [cos12_2]; sqrt_ring
  rw [snakeUnit_on2 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on2_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3)) :
    0.257 ≤ coordAt (π / 4) (snakeUnit t) := by
  have hlen : snakeT 3 = snakeT 2 + 2 * √3 := snakeT_succ 2
  have hC : Real.cos (π / 6 - π / 4) = cos12 23 := cos_eq_cos12 23 (-1) (by push_cast; ring)
  have hρ : (2 - √3) ≤ 2 - √3 + (t - snakeT 2) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 23 := by
    rw [cos12_23]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 - √3) * cos12 23 =
      (-(1 / 4) * √2 + (1 / 4) * (√2 * √3)) := by
    rw [cos12_23]; sqrt_ring
  rw [snakeUnit_on2 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on2_coordAt90_le {t : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3)) :
    coordAt (π / 2) (snakeUnit t) ≤ 1.868 := by
  have hlen : snakeT 3 = snakeT 2 + 2 * √3 := snakeT_succ 2
  have hC : Real.cos (π / 6 - π / 2) = cos12 20 := cos_eq_cos12 20 (-1) (by push_cast; ring)
  have hρ : 2 - √3 + (t - snakeT 2) ≤ (2 + √3) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 20 := by
    rw [cos12_20]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 + √3) * cos12 20 =
      (1 + (1 / 2) * √3) := by
    rw [cos12_20]; sqrt_ring
  rw [snakeUnit_on2 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on2_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3)) :
    0.132 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hlen : snakeT 3 = snakeT 2 + 2 * √3 := snakeT_succ 2
  have hC : Real.cos (π / 6 - π / 2) = cos12 20 := cos_eq_cos12 20 (-1) (by push_cast; ring)
  have hρ : (2 - √3) ≤ 2 - √3 + (t - snakeT 2) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 20 := by
    rw [cos12_20]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 - √3) * cos12 20 =
      (1 - (1 / 2) * √3) := by
    rw [cos12_20]; sqrt_ring
  rw [snakeUnit_on2 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on2_coordAt150_le {t : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3)) :
    coordAt (5 * π / 6) (snakeUnit t) ≤ (-0.132) := by
  have hlen : snakeT 3 = snakeT 2 + 2 * √3 := snakeT_succ 2
  have hC : Real.cos (π / 6 - 5 * π / 6) = cos12 16 := cos_eq_cos12 16 (-1) (by push_cast; ring)
  have hρ : (2 - √3) ≤ 2 - √3 + (t - snakeT 2) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : cos12 16 ≤ 0 := by
    rw [cos12_16]; sqrt_linarith
  have h1 := mul_le_mul_of_nonpos_right hρ hC0
  have h2 : (2 - √3) * cos12 16 =
      (-1 + (1 / 2) * √3) := by
    rw [cos12_16]; sqrt_ring
  rw [snakeUnit_on2 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on3_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4)) :
    3.603 ≤ coordAt (π / 4) (snakeUnit t) := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 4 = snakeT 3 + 7 * π / 6 := snakeT_succ 3
  have hpc : coordAt (π / 4) (pt (1 + √3) (1 + √3)) =
      (√2 + (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := -(π / 3) + (t - snakeT 3) - π / 4) (0)
    (k₁ := 5) (k₂ := 19) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 5) (cos12 19) ≤ 0.25883 :=
    max_le (by rw [cos12_5]; sqrt_linarith) (by rw [cos12_19]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on3 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on3_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4)) :
    1.864 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hcψ : Real.cos (π / 2) = cos12 6 := cos_eq_cos12 6 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 2) = cos12 0 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 0 (0) (by push_cast; ring)
  have hlen : snakeT 4 = snakeT 3 + 7 * π / 6 := snakeT_succ 3
  have hpc : coordAt (π / 2) (pt (1 + √3) (1 + √3)) =
      (1 + √3) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_6, cos12_0]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := -(π / 3) + (t - snakeT 3) - π / 2) (0)
    (k₁ := 2) (k₂ := 16) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 2) (cos12 16) ≤ 0.86604 :=
    max_le (by rw [cos12_2]; sqrt_linarith) (by rw [cos12_16]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on3 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on4_coordAt0_le {t : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5)) :
    coordAt (0) (snakeUnit t) ≤ 1.868 := by
  have hlen : snakeT 5 = snakeT 4 + (1 + √3) := snakeT_succ 4
  have hC : Real.cos (π / 3 - 0) = cos12 4 := cos_eq_cos12 4 (0) (by push_cast; ring)
  have hρ : snakeK - (t - snakeT 4) ≤ (2 + √3) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 4 := by
    rw [cos12_4]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 + √3) * cos12 4 =
      (1 + (1 / 2) * √3) := by
    rw [cos12_4]; sqrt_ring
  rw [snakeUnit_on4 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on4_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5)) :
    0.964 ≤ coordAt (π / 4) (snakeUnit t) := by
  have hlen : snakeT 5 = snakeT 4 + (1 + √3) := snakeT_succ 4
  have hC : Real.cos (π / 3 - π / 4) = cos12 1 := cos_eq_cos12 1 (0) (by push_cast; ring)
  have hρ : (1) ≤ snakeK - (t - snakeT 4) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 1 := by
    rw [cos12_1]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (1) * cos12 1 =
      ((1 / 4) * √2 + (1 / 4) * (√2 * √3)) := by
    rw [cos12_1]; sqrt_ring
  rw [snakeUnit_on4 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on4_coordAt90_le {t : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5)) :
    coordAt (π / 2) (snakeUnit t) ≤ 3.234 := by
  have hlen : snakeT 5 = snakeT 4 + (1 + √3) := snakeT_succ 4
  have hC : Real.cos (π / 3 - π / 2) = cos12 22 := cos_eq_cos12 22 (-1) (by push_cast; ring)
  have hρ : snakeK - (t - snakeT 4) ≤ (2 + √3) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 22 := by
    rw [cos12_22]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 + √3) * cos12 22 =
      ((3 / 2) + √3) := by
    rw [cos12_22]; sqrt_ring
  rw [snakeUnit_on4 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on4_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5)) :
    0.864 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hlen : snakeT 5 = snakeT 4 + (1 + √3) := snakeT_succ 4
  have hC : Real.cos (π / 3 - π / 2) = cos12 22 := cos_eq_cos12 22 (-1) (by push_cast; ring)
  have hρ : (1) ≤ snakeK - (t - snakeT 4) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 22 := by
    rw [cos12_22]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (1) * cos12 22 =
      ((1 / 2) * √3) := by
    rw [cos12_22]; sqrt_ring
  rw [snakeUnit_on4 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on4_coordAt150_le {t : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5)) :
    coordAt (5 * π / 6) (snakeUnit t) ≤ 0.002 := by
  have hlen : snakeT 5 = snakeT 4 + (1 + √3) := snakeT_succ 4
  have hC : Real.cos (π / 3 - 5 * π / 6) = cos12 18 := cos_eq_cos12 18 (-1) (by push_cast; ring)
  have hρ : snakeK - (t - snakeT 4) ≤ (2 + √3) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 18 := cos12_18.ge
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 + √3) * cos12 18 =
      0 := by
    rw [cos12_18]; sqrt_ring
  rw [snakeUnit_on4 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on4_coordAt150_ge {t : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5)) :
    (-0.002) ≤ coordAt (5 * π / 6) (snakeUnit t) := by
  have hlen : snakeT 5 = snakeT 4 + (1 + √3) := snakeT_succ 4
  have hC : Real.cos (π / 3 - 5 * π / 6) = cos12 18 := cos_eq_cos12 18 (-1) (by push_cast; ring)
  have hρ : (1) ≤ snakeK - (t - snakeT 4) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 18 := cos12_18.ge
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (1) * cos12 18 =
      0 := by
    rw [cos12_18]; sqrt_ring
  rw [snakeUnit_on4 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on5_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6)) :
    coordAt (π / 4) (snakeUnit t) ≤ 0.968 := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  have hpc : coordAt (π / 4) (pt ((1 - √3) / 2) ((1 + √3) / 2)) =
      ((1 / 2) * √2) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := 11 * π / 6 - (t - snakeT 5) - π / 4) (0)
    (k₁ := 13) (k₂ := 19) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 13) (cos12 19) ≤ 0.25883 :=
    max_le (by rw [cos12_13]; sqrt_linarith) (by rw [cos12_19]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on5 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on5_coordAt75_ge {t : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6)) :
    0.223 ≤ coordAt (5 * π / 12) (snakeUnit t) := by
  have hcψ : Real.cos (5 * π / 12) = cos12 5 := cos_eq_cos12 5 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 12) = cos12 23 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 23 (-1) (by push_cast; ring)
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  have hpc : coordAt (5 * π / 12) (pt ((1 - √3) / 2) ((1 + √3) / 2)) =
      ((1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_5, cos12_23]
    sqrt_ring
  have hc := Real.neg_one_le_cos (11 * π / 6 - (t - snakeT 5) - 5 * π / 12)
  rw [snakeUnit_on5 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on5_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6)) :
    0.364 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hcψ : Real.cos (π / 2) = cos12 6 := cos_eq_cos12 6 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 2) = cos12 0 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 0 (0) (by push_cast; ring)
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  have hpc : coordAt (π / 2) (pt ((1 - √3) / 2) ((1 + √3) / 2)) =
      ((1 / 2) + (1 / 2) * √3) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_6, cos12_0]
    sqrt_ring
  have hc := Real.neg_one_le_cos (11 * π / 6 - (t - snakeT 5) - π / 2)
  rw [snakeUnit_on5 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on5_coordAt150_le {t : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6)) :
    coordAt (5 * π / 6) (snakeUnit t) ≤ 1.002 := by
  have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  have hpc : coordAt (5 * π / 6) (pt ((1 - √3) / 2) ((1 + √3) / 2)) =
      (1) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := 11 * π / 6 - (t - snakeT 5) - 5 * π / 6) (0)
    (k₁ := 6) (k₂ := 12) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 6) (cos12 12) ≤ 0.00001 :=
    max_le (by rw [cos12_6]; sqrt_linarith) (by rw [cos12_12]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on5 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on5_coordAt150_ge {t : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6)) :
    (-0.002) ≤ coordAt (5 * π / 6) (snakeUnit t) := by
  have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  have hpc : coordAt (5 * π / 6) (pt ((1 - √3) / 2) ((1 + √3) / 2)) =
      (1) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := 11 * π / 6 - (t - snakeT 5) - 5 * π / 6) (0)
    (k₁ := 18) (k₂ := 24) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 18) (cos12 24) ≤ 1.00001 :=
    max_le (by rw [cos12_18]; sqrt_linarith) (by rw [cos12_24]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on5 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on6_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7)) :
    coordAt (π / 4) (snakeUnit t) ≤ (-0.257) := by
  have hlen : snakeT 7 = snakeT 6 + (1 + √3) := snakeT_succ 6
  have hC : Real.cos (5 * π / 6 - π / 4) = cos12 7 := cos_eq_cos12 7 (0) (by push_cast; ring)
  have hρ : (1) ≤ 1 + (t - snakeT 6) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : cos12 7 ≤ 0 := by
    rw [cos12_7]; sqrt_linarith
  have h1 := mul_le_mul_of_nonpos_right hρ hC0
  have h2 : (1) * cos12 7 =
      ((1 / 4) * √2 - (1 / 4) * (√2 * √3)) := by
    rw [cos12_7]; sqrt_ring
  rw [snakeUnit_on6 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on6_coordAt75_ge {t : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7)) :
    0.257 ≤ coordAt (5 * π / 12) (snakeUnit t) := by
  have hlen : snakeT 7 = snakeT 6 + (1 + √3) := snakeT_succ 6
  have hC : Real.cos (5 * π / 6 - 5 * π / 12) = cos12 5 := cos_eq_cos12 5 (0) (by push_cast; ring)
  have hρ : (1) ≤ 1 + (t - snakeT 6) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 5 := by
    rw [cos12_5]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (1) * cos12 5 =
      (-(1 / 4) * √2 + (1 / 4) * (√2 * √3)) := by
    rw [cos12_5]; sqrt_ring
  rw [snakeUnit_on6 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on6_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7)) :
    0.498 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hlen : snakeT 7 = snakeT 6 + (1 + √3) := snakeT_succ 6
  have hC : Real.cos (5 * π / 6 - π / 2) = cos12 4 := cos_eq_cos12 4 (0) (by push_cast; ring)
  have hρ : (1) ≤ 1 + (t - snakeT 6) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 4 := by
    rw [cos12_4]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (1) * cos12 4 =
      ((1 / 2)) := by
    rw [cos12_4]; sqrt_ring
  rw [snakeUnit_on6 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on7_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8)) :
    coordAt (π / 4) (snakeUnit t) ≤ 1.002 := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 8 = snakeT 7 + 7 * π / 6 := snakeT_succ 7
  have hpc : coordAt (π / 4) (pt (-1 - √3) (1 + √3)) =
      0 := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hc := Real.cos_le_one (4 * π / 3 - (t - snakeT 7) - π / 4)
  rw [snakeUnit_on7 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on7_coordAt75_ge {t : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8)) :
    0.964 ≤ coordAt (5 * π / 12) (snakeUnit t) := by
  have hcψ : Real.cos (5 * π / 12) = cos12 5 := cos_eq_cos12 5 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 12) = cos12 23 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 23 (-1) (by push_cast; ring)
  have hlen : snakeT 8 = snakeT 7 + 7 * π / 6 := snakeT_succ 7
  have hpc : coordAt (5 * π / 12) (pt (-1 - √3) (1 + √3)) =
      ((1 / 2) * √2 + (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_5, cos12_23]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := 4 * π / 3 - (t - snakeT 7) - 5 * π / 12) (0)
    (k₁ := 9) (k₂ := 23) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 9) (cos12 23) ≤ 0.96594 :=
    max_le (by rw [cos12_9]; sqrt_linarith) (by rw [cos12_23]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on7 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on7_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8)) :
    1.864 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hcψ : Real.cos (π / 2) = cos12 6 := cos_eq_cos12 6 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 2) = cos12 0 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 0 (0) (by push_cast; ring)
  have hlen : snakeT 8 = snakeT 7 + 7 * π / 6 := snakeT_succ 7
  have hpc : coordAt (π / 2) (pt (-1 - √3) (1 + √3)) =
      (1 + √3) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_6, cos12_0]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := 4 * π / 3 - (t - snakeT 7) - π / 2) (0)
    (k₁ := 8) (k₂ := 22) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 8) (cos12 22) ≤ 0.86604 :=
    max_le (by rw [cos12_8]; sqrt_linarith) (by rw [cos12_22]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on7 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on7_coordAt150_ge {t : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8)) :
    3.230 ≤ coordAt (5 * π / 6) (snakeUnit t) := by
  have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
  have hlen : snakeT 8 = snakeT 7 + 7 * π / 6 := snakeT_succ 7
  have hpc : coordAt (5 * π / 6) (pt (-1 - √3) (1 + √3)) =
      (2 + √3) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := 4 * π / 3 - (t - snakeT 7) - 5 * π / 6) (0)
    (k₁ := 4) (k₂ := 18) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 4) (cos12 18) ≤ 0.50001 :=
    max_le (by rw [cos12_4]; sqrt_linarith) (by rw [cos12_18]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on7 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on8_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9)) :
    coordAt (π / 4) (snakeUnit t) ≤ 0.968 := by
  have hlen : snakeT 9 = snakeT 8 + (snakeK - snakeE) := snakeT_succ 8
  have hC : Real.cos (2 * π / 3 - π / 4) = cos12 5 := cos_eq_cos12 5 (0) (by push_cast; ring)
  have hρ : snakeK - (t - snakeT 8) ≤ (2 + √3) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 5 := by
    rw [cos12_5]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 + √3) * cos12 5 =
      ((1 / 4) * √2 + (1 / 4) * (√2 * √3)) := by
    rw [cos12_5]; sqrt_ring
  rw [snakeUnit_on8 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on8_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9)) :
    0.764 ≤ coordAt (π / 4) (snakeUnit t) := by
  have hlen : snakeT 9 = snakeT 8 + (snakeK - snakeE) := snakeT_succ 8
  have hC : Real.cos (2 * π / 3 - π / 4) = cos12 5 := cos_eq_cos12 5 (0) (by push_cast; ring)
  have hρ : (-2 + 3 * √2 - √3 + (√2 * √3)) ≤ snakeK - (t - snakeT 8) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 5 := by
    rw [cos12_5]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (-2 + 3 * √2 - √3 + (√2 * √3)) * cos12 5 =
      (-(1 / 4) * √2 + √3 - (1 / 4) * (√2 * √3)) := by
    rw [cos12_5]; sqrt_ring
  rw [snakeUnit_on8 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on8_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9)) :
    2.562 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hlen : snakeT 9 = snakeT 8 + (snakeK - snakeE) := snakeT_succ 8
  have hC : Real.cos (2 * π / 3 - π / 2) = cos12 2 := cos_eq_cos12 2 (0) (by push_cast; ring)
  have hρ : (-2 + 3 * √2 - √3 + (√2 * √3)) ≤ snakeK - (t - snakeT 8) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 2 := by
    rw [cos12_2]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (-2 + 3 * √2 - √3 + (√2 * √3)) * cos12 2 =
      (-(3 / 2) + (3 / 2) * √2 - √3 + (3 / 2) * (√2 * √3)) := by
    rw [cos12_2]; sqrt_ring
  rw [snakeUnit_on8 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on8_coordAt150_ge {t : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9)) :
    2.562 ≤ coordAt (5 * π / 6) (snakeUnit t) := by
  have hlen : snakeT 9 = snakeT 8 + (snakeK - snakeE) := snakeT_succ 8
  have hC : Real.cos (2 * π / 3 - 5 * π / 6) = cos12 22 := cos_eq_cos12 22 (-1) (by push_cast; ring)
  have hρ : (-2 + 3 * √2 - √3 + (√2 * √3)) ≤ snakeK - (t - snakeT 8) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 22 := by
    rw [cos12_22]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (-2 + 3 * √2 - √3 + (√2 * √3)) * cos12 22 =
      (-(3 / 2) + (3 / 2) * √2 - √3 + (3 / 2) * (√2 * √3)) := by
    rw [cos12_22]; sqrt_ring
  rw [snakeUnit_on8 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on9_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10)) :
    coordAt (π / 4) (snakeUnit t) ≤ 0.768 := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 10 = snakeT 9 + π / 4 := snakeT_succ 9
  have hpc : coordAt (π / 4) (pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2)) =
      (-(1 / 2) * √2 + √3 - (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := π / 6 - (t - snakeT 9) - π / 4) (1)
    (k₁ := 20) (k₂ := 23) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 20) (cos12 23) ≤ 0.96594 :=
    max_le (by rw [cos12_20]; sqrt_linarith) (by rw [cos12_23]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on9 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on9_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10)) :
    0.298 ≤ coordAt (π / 4) (snakeUnit t) := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 10 = snakeT 9 + π / 4 := snakeT_succ 9
  have hpc : coordAt (π / 4) (pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2)) =
      (-(1 / 2) * √2 + √3 - (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := π / 6 - (t - snakeT 9) - π / 4) (0)
    (k₁ := 8) (k₂ := 11) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 8) (cos12 11) ≤ -0.49999 :=
    max_le (by rw [cos12_8]; sqrt_linarith) (by rw [cos12_11]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on9 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on9_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10)) :
    1.803 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hcψ : Real.cos (π / 2) = cos12 6 := cos_eq_cos12 6 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 2) = cos12 0 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 0 (0) (by push_cast; ring)
  have hlen : snakeT 10 = snakeT 9 + π / 4 := snakeT_succ 9
  have hpc : coordAt (π / 2) (pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2)) =
      (-2 + (3 / 2) * √2 - √3 + (3 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_6, cos12_0]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := π / 6 - (t - snakeT 9) - π / 2) (0)
    (k₁ := 5) (k₂ := 8) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 5) (cos12 8) ≤ 0.25883 :=
    max_le (by rw [cos12_5]; sqrt_linarith) (by rw [cos12_8]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on9 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on9_coordAt150_le {t : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10)) :
    coordAt (5 * π / 6) (snakeUnit t) ≤ 2.566 := by
  have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
  have hlen : snakeT 10 = snakeT 9 + π / 4 := snakeT_succ 9
  have hpc : coordAt (5 * π / 6) (pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2)) =
      (-1 + (3 / 2) * √2 - √3 + (3 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := π / 6 - (t - snakeT 9) - 5 * π / 6) (1)
    (k₁ := 13) (k₂ := 16) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 13) (cos12 16) ≤ -0.49999 :=
    max_le (by rw [cos12_13]; sqrt_linarith) (by rw [cos12_16]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on9 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on9_coordAt150_ge {t : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10)) :
    2.096 ≤ coordAt (5 * π / 6) (snakeUnit t) := by
  have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
  have hlen : snakeT 10 = snakeT 9 + π / 4 := snakeT_succ 9
  have hpc : coordAt (5 * π / 6) (pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2)) =
      (-1 + (3 / 2) * √2 - √3 + (3 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := π / 6 - (t - snakeT 9) - 5 * π / 6) (0)
    (k₁ := 1) (k₂ := 4) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 1) (cos12 4) ≤ 0.96594 :=
    max_le (by rw [cos12_1]; sqrt_linarith) (by rw [cos12_4]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on9 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on10_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11)) :
    coordAt (π / 4) (snakeUnit t) ≤ 1.802 := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 11 = snakeT 10 + 4 * π / 3 := snakeT_succ 10
  have hpc : coordAt (π / 4) (pt (1 - √2) (snakeE - √2)) =
      (1 - (1 / 2) * √2 + √3 - (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := -(13 * π / 12) + (t - snakeT 10) - π / 4) (1)
    (k₁ := 8) (k₂ := 24) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 8) (cos12 24) ≤ 1.00001 :=
    max_le (by rw [cos12_8]; sqrt_linarith) (by rw [cos12_24]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on10 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on10_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11)) :
    (-0.202) ≤ coordAt (π / 4) (snakeUnit t) := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 11 = snakeT 10 + 4 * π / 3 := snakeT_succ 10
  have hpc : coordAt (π / 4) (pt (1 - √2) (snakeE - √2)) =
      (1 - (1 / 2) * √2 + √3 - (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hc := Real.neg_one_le_cos (-(13 * π / 12) + (t - snakeT 10) - π / 4)
  rw [snakeUnit_on10 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on10_coordAt75_ge {t : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11)) :
    0.384 ≤ coordAt (5 * π / 12) (snakeUnit t) := by
  have hcψ : Real.cos (5 * π / 12) = cos12 5 := cos_eq_cos12 5 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 12) = cos12 23 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 23 (-1) (by push_cast; ring)
  have hlen : snakeT 11 = snakeT 10 + 4 * π / 3 := snakeT_succ 10
  have hpc : coordAt (5 * π / 12) (pt (1 - √2) (snakeE - √2)) =
      (3 - (3 / 2) * √2 + √3 - (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_5, cos12_23]
    sqrt_ring
  have hc := Real.neg_one_le_cos (-(13 * π / 12) + (t - snakeT 10) - 5 * π / 12)
  rw [snakeUnit_on10 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on10_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11)) :
    0.544 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hcψ : Real.cos (π / 2) = cos12 6 := cos_eq_cos12 6 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 2) = cos12 0 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 0 (0) (by push_cast; ring)
  have hlen : snakeT 11 = snakeT 10 + 4 * π / 3 := snakeT_succ 10
  have hpc : coordAt (π / 2) (pt (1 - √2) (snakeE - √2)) =
      (-2 + 2 * √2 - √3 + (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_6, cos12_0]
    sqrt_ring
  have hc := Real.neg_one_le_cos (-(13 * π / 12) + (t - snakeT 10) - π / 2)
  rw [snakeUnit_on10 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on10_coordAt150_le {t : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11)) :
    coordAt (5 * π / 6) (snakeUnit t) ≤ 2.100 := by
  have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
  have hlen : snakeT 11 = snakeT 10 + 4 * π / 3 := snakeT_succ 10
  have hpc : coordAt (5 * π / 6) (pt (1 - √2) (snakeE - √2)) =
      (-1 + √2 - √3 + (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := -(13 * π / 12) + (t - snakeT 10) - 5 * π / 6) (1)
    (k₁ := 1) (k₂ := 17) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 1) (cos12 17) ≤ 0.96594 :=
    max_le (by rw [cos12_1]; sqrt_linarith) (by rw [cos12_17]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on10 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on10_coordAt150_ge {t : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11)) :
    0.130 ≤ coordAt (5 * π / 6) (snakeUnit t) := by
  have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
  have hlen : snakeT 11 = snakeT 10 + 4 * π / 3 := snakeT_succ 10
  have hpc : coordAt (5 * π / 6) (pt (1 - √2) (snakeE - √2)) =
      (-1 + √2 - √3 + (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hc := Real.neg_one_le_cos (-(13 * π / 12) + (t - snakeT 10) - 5 * π / 6)
  rw [snakeUnit_on10 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on11_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 11) (snakeT 12)) :
    coordAt (π / 4) (snakeUnit t) ≤ 2.095 := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 12 = snakeT 11 + π / 4 := snakeT_succ 11
  have hpc : coordAt (π / 4) (pt 1 snakeE) =
      (3 - (1 / 2) * √2 + √3 - (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hcos := cos_le_max_cos12 (θ := 5 * π / 4 - (t - snakeT 11) - π / 4) (0)
    (k₁ := 9) (k₂ := 12) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 9) (cos12 12) ≤ -0.70710 :=
    max_le (by rw [cos12_9]; sqrt_linarith) (by rw [cos12_12]; sqrt_linarith)
  have hc := hcos.trans hm
  rw [snakeUnit_on11 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on11_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 11) (snakeT 12)) :
    1.798 ≤ coordAt (π / 4) (snakeUnit t) := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 12 = snakeT 11 + π / 4 := snakeT_succ 11
  have hpc : coordAt (π / 4) (pt 1 snakeE) =
      (3 - (1 / 2) * √2 + √3 - (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := 5 * π / 4 - (t - snakeT 11) - π / 4) (0)
    (k₁ := 21) (k₂ := 24) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 21) (cos12 24) ≤ 1.00001 :=
    max_le (by rw [cos12_21]; sqrt_linarith) (by rw [cos12_24]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on11 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on11_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 11) (snakeT 12)) :
    2.251 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hcψ : Real.cos (π / 2) = cos12 6 := cos_eq_cos12 6 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 2) = cos12 0 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 0 (0) (by push_cast; ring)
  have hlen : snakeT 12 = snakeT 11 + π / 4 := snakeT_succ 11
  have hpc : coordAt (π / 2) (pt 1 snakeE) =
      (-2 + 3 * √2 - √3 + (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_6, cos12_0]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := 5 * π / 4 - (t - snakeT 11) - π / 2) (0)
    (k₁ := 18) (k₂ := 21) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 18) (cos12 21) ≤ 0.70712 :=
    max_le (by rw [cos12_18]; sqrt_linarith) (by rw [cos12_21]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on11 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on11_coordAt150_ge {t : ℝ} (ht : t ∈ Icc (snakeT 11) (snakeT 12)) :
    0.871 ≤ coordAt (5 * π / 6) (snakeUnit t) := by
  have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 0 (by push_cast; ring)
  have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
  have hlen : snakeT 12 = snakeT 11 + π / 4 := snakeT_succ 11
  have hpc : coordAt (5 * π / 6) (pt 1 snakeE) =
      (-1 + (3 / 2) * √2 - √3 + (1 / 2) * (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hcos := neg_max_cos12_le_cos (θ := 5 * π / 4 - (t - snakeT 11) - 5 * π / 6) (0)
    (k₁ := 14) (k₂ := 17) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen],
      by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hm : max (cos12 14) (cos12 17) ≤ -0.25881 :=
    max_le (by rw [cos12_14]; sqrt_linarith) (by rw [cos12_17]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  rw [snakeUnit_on11 ht, coordAt_add, hpc, coordAt_angleDirection]
  sqrt_linarith

theorem snakeUnit_on12_coordAt45_le {t : ℝ} (ht : t ∈ Icc (snakeT 12) (snakeT 13)) :
    coordAt (π / 4) (snakeUnit t) ≤ 2.641 := by
  have hlen : snakeT 13 = snakeT 12 + (snakeK - snakeE) := snakeT_succ 12
  have hC : Real.cos (π / 2 - π / 4) = cos12 3 := cos_eq_cos12 3 (0) (by push_cast; ring)
  have hρ : snakeE + (t - snakeT 12) ≤ (2 + √3) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 3 := by
    rw [cos12_3]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (2 + √3) * cos12 3 =
      (√2 + (1 / 2) * (√2 * √3)) := by
    rw [cos12_3]; sqrt_ring
  rw [snakeUnit_on12 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on12_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 12) (snakeT 13)) :
    2.091 ≤ coordAt (π / 4) (snakeUnit t) := by
  have hlen : snakeT 13 = snakeT 12 + (snakeK - snakeE) := snakeT_succ 12
  have hC : Real.cos (π / 2 - π / 4) = cos12 3 := cos_eq_cos12 3 (0) (by push_cast; ring)
  have hρ : (-2 + 3 * √2 - √3 + (√2 * √3)) ≤ snakeE + (t - snakeT 12) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 3 := by
    rw [cos12_3]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (-2 + 3 * √2 - √3 + (√2 * √3)) * cos12 3 =
      (3 - √2 + √3 - (1 / 2) * (√2 * √3)) := by
    rw [cos12_3]; sqrt_ring
  rw [snakeUnit_on12 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on12_coordAt90_ge {t : ℝ} (ht : t ∈ Icc (snakeT 12) (snakeT 13)) :
    2.958 ≤ coordAt (π / 2) (snakeUnit t) := by
  have hlen : snakeT 13 = snakeT 12 + (snakeK - snakeE) := snakeT_succ 12
  have hC : Real.cos (π / 2 - π / 2) = cos12 0 := cos_eq_cos12 0 (0) (by push_cast; ring)
  have hρ : (-2 + 3 * √2 - √3 + (√2 * √3)) ≤ snakeE + (t - snakeT 12) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 0 := by
    rw [cos12_0]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (-2 + 3 * √2 - √3 + (√2 * √3)) * cos12 0 =
      (-2 + 3 * √2 - √3 + (√2 * √3)) := by
    rw [cos12_0]; sqrt_ring
  rw [snakeUnit_on12 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on12_coordAt150_ge {t : ℝ} (ht : t ∈ Icc (snakeT 12) (snakeT 13)) :
    1.478 ≤ coordAt (5 * π / 6) (snakeUnit t) := by
  have hlen : snakeT 13 = snakeT 12 + (snakeK - snakeE) := snakeT_succ 12
  have hC : Real.cos (π / 2 - 5 * π / 6) = cos12 20 := cos_eq_cos12 20 (-1) (by push_cast; ring)
  have hρ : (-2 + 3 * √2 - √3 + (√2 * √3)) ≤ snakeE + (t - snakeT 12) := by
    linarith [ht.1, ht.2, hlen, snakeT_zero, snakeK_eq, snakeE_eq]
  have hC0 : 0 ≤ cos12 20 := by
    rw [cos12_20]; sqrt_linarith
  have h1 := mul_le_mul_of_nonneg_right hρ hC0
  have h2 : (-2 + 3 * √2 - √3 + (√2 * √3)) * cos12 20 =
      (-1 + (3 / 2) * √2 - (1 / 2) * √3 + (1 / 2) * (√2 * √3)) := by
    rw [cos12_20]; sqrt_ring
  rw [snakeUnit_on12 ht, coordAt_smul, coordAt_angleDirection, hC]
  sqrt_linarith

theorem snakeUnit_on13_coordAt45_ge {t : ℝ} (ht : t ∈ Icc (snakeT 13) (snakeT 14)) :
    2.637 ≤ coordAt (π / 4) (snakeUnit t) := by
  have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 0 (by push_cast; ring)
  have hsψ : Real.sin (π / 4) = cos12 21 := by
    rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
  have hlen : snakeT 14 = snakeT 13 + 3 * π * snakeK / 2 := snakeT_succ 13
  have hpc : coordAt (π / 4) (pt snakeK snakeK) =
      (2 * √2 + (√2 * √3)) := by
    rw [coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hu0 : 0 ≤ (t - snakeT 13) / snakeK := div_nonneg (by linarith [ht.1]) snakeK_pos.le
  have hu1 : (t - snakeT 13) / snakeK ≤ 3 * π / 2 := by
    rw [div_le_iff₀ snakeK_pos]; nlinarith [ht.2, hlen]
  have hcos := neg_max_cos12_le_cos (θ := π - (t - snakeT 13) / snakeK - π / 4) (0)
    (k₁ := 3) (k₂ := 21) (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen, hu0, hu1],
      by push_cast; linarith [ht.1, ht.2, hlen, hu0, hu1]⟩
  have hm : max (cos12 3) (cos12 21) ≤ 0.70712 :=
    max_le (by rw [cos12_3]; sqrt_linarith) (by rw [cos12_21]; sqrt_linarith)
  have hc := (neg_le_neg hm).trans hcos
  have hKc := mul_le_mul_of_nonneg_left hc snakeK_pos.le
  rw [snakeUnit_on13 ht, coordAt_add, hpc, coordAt_smul, coordAt_angleDirection]
  simp only [snakeK] at hKc ⊢
  sqrt_linarith

theorem snakeUnit_ne_0_2 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 2) (snakeT 3)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt45_le ht
  have h2 := snakeUnit_on2_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_3 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 3) (snakeT 4)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt45_le ht
  have h2 := snakeUnit_on3_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_4 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 4) (snakeT 5)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt45_le ht
  have h2 := snakeUnit_on4_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_5 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 5) (snakeT 6)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt75_le ht
  have h2 := snakeUnit_on5_coordAt75_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_6 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 6) (snakeT 7)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt75_le ht
  have h2 := snakeUnit_on6_coordAt75_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_7 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 7) (snakeT 8)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt75_le ht
  have h2 := snakeUnit_on7_coordAt75_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_8 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 8) (snakeT 9)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt45_le ht
  have h2 := snakeUnit_on8_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt45_le ht
  have h2 := snakeUnit_on9_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt75_le ht
  have h2 := snakeUnit_on10_coordAt75_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt45_le ht
  have h2 := snakeUnit_on11_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt45_le ht
  have h2 := snakeUnit_on12_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_0_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on0_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_3 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 3) (snakeT 4)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt45_le ht
  have h2 := snakeUnit_on3_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_4 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 4) (snakeT 5)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt45_le ht
  have h2 := snakeUnit_on4_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_5 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 5) (snakeT 6)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt75_le ht
  have h2 := snakeUnit_on5_coordAt75_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_6 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 6) (snakeT 7)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt75_le ht
  have h2 := snakeUnit_on6_coordAt75_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_7 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 7) (snakeT 8)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt75_le ht
  have h2 := snakeUnit_on7_coordAt75_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_8 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 8) (snakeT 9)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt45_le ht
  have h2 := snakeUnit_on8_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt45_le ht
  have h2 := snakeUnit_on9_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt75_le ht
  have h2 := snakeUnit_on10_coordAt75_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt45_le ht
  have h2 := snakeUnit_on11_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt45_le ht
  have h2 := snakeUnit_on12_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_1_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on1_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_4 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 4) (snakeT 5)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt150_le ht
  have h2 := snakeUnit_on4_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_5 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 5) (snakeT 6)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt150_le ht
  have h2 := snakeUnit_on5_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_6 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 6) (snakeT 7)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt45_ge ht
  have h2 := snakeUnit_on6_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_7 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 7) (snakeT 8)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt150_le ht
  have h2 := snakeUnit_on7_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_8 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 8) (snakeT 9)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt150_le ht
  have h2 := snakeUnit_on8_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt150_le ht
  have h2 := snakeUnit_on9_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt150_le ht
  have h2 := snakeUnit_on10_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt150_le ht
  have h2 := snakeUnit_on11_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_2_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt150_le ht
  have h2 := snakeUnit_on12_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_3_5 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 5) (snakeT 6)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on3_coordAt45_ge ht
  have h2 := snakeUnit_on5_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_3_6 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 6) (snakeT 7)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on3_coordAt45_ge ht
  have h2 := snakeUnit_on6_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_3_7 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 7) (snakeT 8)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on3_coordAt45_ge ht
  have h2 := snakeUnit_on7_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_3_8 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 8) (snakeT 9)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on3_coordAt45_ge ht
  have h2 := snakeUnit_on8_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_3_9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on3_coordAt45_ge ht
  have h2 := snakeUnit_on9_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_3_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on3_coordAt45_ge ht
  have h2 := snakeUnit_on10_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_3_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on3_coordAt45_ge ht
  have h2 := snakeUnit_on11_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_3_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on3_coordAt45_ge ht
  have h2 := snakeUnit_on12_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_4_6 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 6) (snakeT 7)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on4_coordAt45_ge ht
  have h2 := snakeUnit_on6_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_4_7 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 7) (snakeT 8)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on4_coordAt150_le ht
  have h2 := snakeUnit_on7_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_4_8 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 8) (snakeT 9)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on4_coordAt150_le ht
  have h2 := snakeUnit_on8_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_4_9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on4_coordAt45_ge ht
  have h2 := snakeUnit_on9_coordAt45_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_4_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on4_coordAt150_le ht
  have h2 := snakeUnit_on10_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_4_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on4_coordAt150_le ht
  have h2 := snakeUnit_on11_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_4_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on4_coordAt150_le ht
  have h2 := snakeUnit_on12_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_5_7 {t t' : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6))
    (ht' : t' ∈ Icc (snakeT 7) (snakeT 8)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on5_coordAt150_le ht
  have h2 := snakeUnit_on7_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_5_8 {t t' : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6))
    (ht' : t' ∈ Icc (snakeT 8) (snakeT 9)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on5_coordAt150_le ht
  have h2 := snakeUnit_on8_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_5_9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on5_coordAt150_le ht
  have h2 := snakeUnit_on9_coordAt150_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_5_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on5_coordAt45_le ht
  have h2 := snakeUnit_on11_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_5_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on5_coordAt45_le ht
  have h2 := snakeUnit_on12_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_5_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on5_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_6_8 {t t' : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7))
    (ht' : t' ∈ Icc (snakeT 8) (snakeT 9)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on6_coordAt45_le ht
  have h2 := snakeUnit_on8_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_6_9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on6_coordAt45_le ht
  have h2 := snakeUnit_on9_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_6_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on6_coordAt45_le ht
  have h2 := snakeUnit_on10_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_6_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on6_coordAt45_le ht
  have h2 := snakeUnit_on11_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_6_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on6_coordAt45_le ht
  have h2 := snakeUnit_on12_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_6_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on6_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_7_9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on7_coordAt150_ge ht
  have h2 := snakeUnit_on9_coordAt150_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_7_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on7_coordAt150_ge ht
  have h2 := snakeUnit_on10_coordAt150_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_7_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on7_coordAt45_le ht
  have h2 := snakeUnit_on11_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_7_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on7_coordAt45_le ht
  have h2 := snakeUnit_on12_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_7_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on7_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_8_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on8_coordAt150_ge ht
  have h2 := snakeUnit_on10_coordAt150_le ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_8_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on8_coordAt45_le ht
  have h2 := snakeUnit_on11_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_8_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on8_coordAt45_le ht
  have h2 := snakeUnit_on12_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_8_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on8_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_9_11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on9_coordAt45_le ht
  have h2 := snakeUnit_on11_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_9_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on9_coordAt45_le ht
  have h2 := snakeUnit_on12_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_9_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on9_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_10_12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on10_coordAt45_le ht
  have h2 := snakeUnit_on12_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_10_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on10_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

theorem snakeUnit_ne_11_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 11) (snakeT 12))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on11_coordAt45_le ht
  have h2 := snakeUnit_on13_coordAt45_ge ht'
  rw [h] at h1
  linarith

end Drawable
