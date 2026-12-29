module

public import TopComb.CapCovering.Basic
import Mathlib.Tactic.LinearCombination

/-! # Two estimates for the enclosing cap, arXiv:2006.02192 -/

@[expose] public section
noncomputable section
namespace TopComb.CapCovering

open Real InnerProductGeometry
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector inequality in the cap form of Lemma 4. -/
theorem angle_of_large_sum {w c : E} (hc : ‖c‖ = 1) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < π/2)
    (hw : sin b ≤ ‖w‖) (hr : ‖w - sin a • c‖ ≤ sin (b-a)) :
    angle w c ≤ b - a := by
  have hsa := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hsb := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hb.le hab
  have h₁ : ‖w - sin a • c‖^2 ≤ sin (b-a)^2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hsa.le, hc,
    mul_one] at h₁
  have h₂ : sin b ^ 2 + sin a ^ 2 - sin (b-a)^2 = 2 * sin a * sin b * cos (b-a) := by
    rw [sin_sub,cos_sub]
    linear_combination -(sin b)^2 * sin_sq_add_cos_sq a - (sin a)^2 * sin_sq_add_cos_sq b
  have h₃ : 0 ≤ (‖w‖ - sin b) * (‖w‖ + sin b - 2*sin a*cos (b-a)) := by
    apply mul_nonneg (sub_nonneg.mpr hw)
    nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (b-a)) hsa.le]
  apply angle_le_of_inner ((hsa.trans_le hsb).trans_le hw) hc (by linarith)
    (by linarith [pi_pos])
  apply le_of_mul_le_mul_left _ hsa
  linarith only [h₁,h₂,h₃]

/-- Every point that lies strictly on the positive side for each normal
of the indicated ball segment is in the cap about `w`. -/
theorem angle_of_segment {w y : E} {b : ℝ} (hy : ‖y‖ = 1)
    (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1) (hb : 0 ≤ b) (hb' : b < π/2)
    (hs : ‖w‖ ≤ sin b) (h : ∀ z, ‖z‖ < 1 → ‖w‖^2 ≤ ⟪z,w⟫ → 0 < ⟪z,y⟫) :
    angle w y ≤ b := by
  have hpos := h w hw' (by rw [real_inner_self_eq_norm_sq])
  let t := w - ⟪w,y⟫ • y
  have hty : ⟪t,y⟫ = 0 := by
    simp [t, inner_sub_left, real_inner_smul_left, hy]
  have ht : ‖t‖ ^ 2 = ‖w‖ ^ 2 - ⟪w,y⟫ ^ 2 := by
    unfold t
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hpos.le, hy]
    ring
  have htw : ⟪t,w⟫ = ‖t‖ ^ 2 := by
    rw [ht]
    unfold t
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm y w]
    ring
  have ht' : ‖t‖ ≤ ‖w‖ ^ 2 := by
    by_contra! hlt
    have hp : 0 < ‖t‖ := (sq_nonneg _).trans_lt hlt
    have hz := h ((‖w‖^2 / ‖t‖^2) • t) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_right hlt hp])
      (by rw [real_inner_smul_left, htw, div_mul_cancel₀ _ (by positivity)])
    rw [real_inner_smul_left,hty,mul_zero] at hz
    exact lt_irrefl _ hz
  apply angle_le_of_inner hw hy hb (by linarith [pi_pos])
  apply le_of_sq_le_sq _ hpos.le
  rw [mul_pow, show cos b ^ 2 = 1 - sin b ^ 2 by linarith [sin_sq_add_cos_sq b]]
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hs 2) (sq_nonneg ‖w‖)
  nlinarith [pow_le_pow_left₀ (norm_nonneg t) ht' 2]

end TopComb.CapCovering
