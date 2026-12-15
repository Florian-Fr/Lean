module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Convex.Segment

/-!
# Rays from the origin and segments in the complex plane

For two points `r₁ e^{ia}` and `r₂ e^{ib}` of `ℂ` with `r₁, r₂ > 0` and `|b - a| < π`, the ray
from `0` in direction `e^{iγ}` meets the segment between them if and only if some `γ + 2πk`
lies between `a` and `b` (`exists_mul_exp_mem_segment_iff`). This is the sector lemma used in
the angular count of `EuclideanRips.cycle_le_four`.
-/

@[expose] public section

noncomputable section

open Complex Set Real

namespace EuclideanRips

/-- Two polar forms with positive radii describe the same point only if their angles differ by a
multiple of `2π`. -/
theorem exists_int_of_polar_eq {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : (r₁ : ℂ) * exp (a * I) = r₂ * exp (b * I)) : ∃ n : ℤ, a = b + 2 * π * n := by
  have hn := congrArg (‖·‖) h
  simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos hr₁, abs_of_pos hr₂] at hn
  subst hn
  have hr : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁.ne'
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hr h)
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- Multiplication by a nonzero complex number preserves membership in real segments. -/
theorem mul_mem_segment_iff {c x y z : ℂ} (hc : c ≠ 0) :
    c * z ∈ segment ℝ (c * x) (c * y) ↔ z ∈ segment ℝ x y := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, h⟩
    refine ⟨p, q, hp, hq, hpq, mul_left_cancel₀ hc ?_⟩
    rw [← h, mul_add, mul_smul_comm, mul_smul_comm]
  · rintro ⟨p, q, hp, hq, hpq, h⟩
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    rw [← h, mul_add, mul_smul_comm, mul_smul_comm]

/-- The sector lemma in normal position: the first point on the positive real axis and the second
at an angle `β ∈ [0, π)`. -/
theorem exists_mul_exp_mem_segment_iff_of_nonneg {β γ r₁ r₂ : ℝ} (hβ : 0 ≤ β) (hβπ : β < π)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (∃ s : ℝ, 0 < s ∧ (s : ℂ) * exp (γ * I) ∈ segment ℝ (r₁ : ℂ) (r₂ * exp (β * I))) ↔
      ∃ k : ℤ, γ + 2 * π * k ∈ Icc 0 β := by
  constructor
  · rintro ⟨s, hs, p, q, hp, hq, hpq, h⟩
    set z : ℂ := p • (r₁ : ℂ) + q • ((r₂ : ℂ) * exp (β * I)) with hz
    have hzre : z.re = p * r₁ + q * r₂ * Real.cos β := by
      simp [hz, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; ring
    have hzim : z.im = q * r₂ * Real.sin β := by
      simp [hz, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; ring
    have hpolar : ((‖z‖ : ℝ) : ℂ) * exp (arg z * I) = s * exp (γ * I) := by
      rw [norm_mul_exp_arg_mul_I, h]
    have hz0 : z ≠ 0 := by
      rw [h]; exact mul_ne_zero (by exact_mod_cast hs.ne') (exp_ne_zero _)
    obtain ⟨n, hn⟩ := exists_int_of_polar_eq (norm_pos_iff.mpr hz0) hs hpolar
    refine ⟨n, ?_⟩
    rw [← hn]
    have hsinβ : 0 ≤ Real.sin β := sin_nonneg_of_nonneg_of_le_pi hβ hβπ.le
    refine ⟨arg_nonneg_iff.mpr (by rw [hzim]; positivity), ?_⟩
    by_contra hlt
    push Not at hlt
    -- the imaginary part of `z e^{-iβ}` is `-p r₁ sin β ≤ 0`, but also `‖z‖ sin (arg z - β)`
    have he : exp (((-β : ℝ) : ℂ) * I) = (Real.cos β : ℂ) - (Real.sin β : ℂ) * I := by
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
    have he' : exp ((β : ℂ) * I) = (Real.cos β : ℂ) + (Real.sin β : ℂ) * I := by
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have hrot : (z * exp (((-β : ℝ) : ℂ) * I)).im = -(p * r₁ * Real.sin β) := by
      rw [hz, he, he']
      simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re]
      ring
    have hrot' : (z * exp (((-β : ℝ) : ℂ) * I)).im = ‖z‖ * Real.sin (arg z - β) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
      rw [mul_assoc, ← Complex.exp_add, show (arg z : ℂ) * I + ((-β : ℝ) : ℂ) * I =
        ((arg z - β : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul, exp_ofReal_mul_I_im]
    have hle : Real.sin (arg z - β) ≤ 0 := by
      have h1 : ‖z‖ * Real.sin (arg z - β) ≤ 0 := by
        rw [← hrot', hrot]; have : 0 ≤ p * r₁ * Real.sin β := by positivity
        linarith
      by_contra h2; push Not at h2
      linarith [mul_pos (norm_pos_iff.mpr hz0) h2]
    have hπ : arg z - β = π := by
      by_contra hne
      have := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
        (lt_of_le_of_ne (by linarith [arg_le_pi z]) hne)
      linarith
    have hβ0 : β = 0 := by linarith [arg_le_pi z]
    have hargπ : arg z = π := by linarith
    have hre := (arg_eq_pi_iff.mp hargπ).1
    rw [hzre, hβ0, Real.cos_zero] at hre
    nlinarith
  · rintro ⟨k, hk0, hkβ⟩
    set γ' := γ + 2 * π * k
    have hexp : exp (γ * I) = exp (γ' * I) := by
      rw [exp_eq_exp_iff_exists_int]; exact ⟨-k, by simp only [γ']; push_cast; ring⟩
    rw [hexp]
    rcases hβ.eq_or_lt with hβ0 | hβ0
    · subst hβ0
      have : γ' = 0 := le_antisymm hkβ hk0
      refine ⟨r₁, hr₁, ?_⟩
      rw [this]; simpa using left_mem_segment ℝ (r₁ : ℂ) (r₂ : ℂ)
    · have hsβ : 0 < Real.sin β := sin_pos_of_pos_of_lt_pi hβ0 hβπ
      have hp : 0 ≤ Real.sin (β - γ') :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hq : 0 ≤ Real.sin γ' := sin_nonneg_of_nonneg_of_le_pi hk0 (by linarith)
      have hpq : 0 < Real.sin (β - γ') / r₁ + Real.sin γ' / r₂ := by
        rcases hk0.eq_or_lt with h0 | h0
        · rw [← h0, sub_zero, Real.sin_zero, zero_div, add_zero]; exact div_pos hsβ hr₁
        · have := div_pos (sin_pos_of_pos_of_lt_pi h0 (by linarith)) hr₂
          have := div_nonneg hp hr₁.le
          linarith
      set d := Real.sin (β - γ') / r₁ + Real.sin γ' / r₂ with hd_def
      refine ⟨Real.sin β / d, div_pos hsβ hpq, Real.sin (β - γ') / r₁ / d,
        Real.sin γ' / r₂ / d, div_nonneg (div_nonneg hp hr₁.le) hpq.le,
        div_nonneg (div_nonneg hq hr₂.le) hpq.le, by rw [← add_div, div_self hpq.ne'], ?_⟩
      have hd : d ≠ 0 := hpq.ne'
      rw [exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, ofReal_re,
          ofReal_im, I_re, I_im, Complex.real_smul, mul_zero, mul_one, sub_zero, zero_add,
          add_zero, zero_mul, Real.sin_sub, hd_def]
      · field_simp; ring
      · field_simp

/-- The sector lemma: for `r₁, r₂ > 0` and `|b - a| < π`, the ray from `0` in direction
`e^{iγ}` meets the segment between `r₁ e^{ia}` and `r₂ e^{ib}` if and only if some `γ + 2πk` lies
between `a` and `b`. -/
theorem exists_mul_exp_mem_segment_iff {a b γ r₁ r₂ : ℝ} (hab : |b - a| < π) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    (∃ s : ℝ, 0 < s ∧ (s : ℂ) * exp (γ * I) ∈ segment ℝ ((r₁ : ℂ) * exp (a * I))
      (r₂ * exp (b * I))) ↔ ∃ k : ℤ, γ + 2 * π * k ∈ uIcc a b := by
  wlog h : a ≤ b generalizing a b r₁ r₂
  · have := this (by rwa [abs_sub_comm]) hr₂ hr₁ (le_of_not_ge h)
    simp_rw [segment_symm ℝ ((r₁ : ℂ) * _), uIcc_comm a b]
    exact this
  have key : ∀ r x : ℝ, exp (((-a : ℝ) : ℂ) * I) * ((r : ℂ) * exp (x * I)) =
      r * exp (((x - a : ℝ) : ℂ) * I) := by
    intro r x
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have hc : exp (((-a : ℝ) : ℂ) * I) ≠ 0 := exp_ne_zero _
  have hb : b - a < π := by rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab; exact hab
  have e : ∀ s : ℝ, (s : ℂ) * exp (γ * I) ∈ segment ℝ ((r₁ : ℂ) * exp (a * I))
      (r₂ * exp (b * I)) ↔ (s : ℂ) * exp (((γ - a : ℝ) : ℂ) * I) ∈ segment ℝ (r₁ : ℂ)
      (r₂ * exp (((b - a : ℝ) : ℂ) * I)) := by
    intro s
    rw [← mul_mem_segment_iff hc, key, key, key, sub_self, ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one]
  simp_rw [e, exists_mul_exp_mem_segment_iff_of_nonneg (sub_nonneg.mpr h) hb hr₁ hr₂,
    uIcc_of_le h, mem_Icc]
  constructor <;> rintro ⟨k, h₁, h₂⟩ <;> exact ⟨k, by linarith, by linarith⟩

end EuclideanRips
