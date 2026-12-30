module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-vector inequalities for a hyperbolic pairing

The algebraic step of S. H. Chan and I. Pak, *Correlation inequalities for
linear extensions*, Theorem 1.10, equations (1.18) and (1.19). A bound by the
square of a linear functional gives the reverse Cauchy–Schwarz inequality at
every vector of positive square. Testing this inequality on linear combinations
of two other vectors gives the factor two.
-/

@[expose] public section

namespace TopComb.PosetSorting

variable {X : Type*} (B : (X → ℝ) → (X → ℝ) → ℝ)
    (hsym : ∀ f g, B f g = B g f)
    (hadd : ∀ f g h, B (f + g) h = B f h + B g h)
    (hsmul : ∀ (a : ℝ) f g, B (a • f) g = a * B f g)

include hsym hadd hsmul in
private theorem pairing_sq (f g : X → ℝ) (a b : ℝ) :
    B (a • f + b • g) (a • f + b • g) =
      a ^ 2 * B f f + 2 * a * b * B f g + b ^ 2 * B g g := by
  rw [hadd, hsmul, hsmul, hsym f (a • f + b • g), hsym g (a • f + b • g),
    hadd, hadd, hsmul, hsmul, hsmul, hsmul, hsym g f]
  ring

include hsym hadd hsmul in
/-- If a positive multiple of the quadratic form is bounded above by the square
of a linear functional, the pairing satisfies the hyperbolicity inequality. -/
theorem hyperbolic_of_linear_bound (m : (X → ℝ) → ℝ)
    (hmadd : ∀ f g, m (f + g) = m f + m g)
    (hmsmul : ∀ (a : ℝ) f, m (a • f) = a * m f)
    {D : ℝ} (hD : 0 < D) (hbound : ∀ x, D * B x x ≤ (m x) ^ 2)
    (f g : X → ℝ) (hg : 0 < B g g) :
    B f f * B g g ≤ (B f g) ^ 2 := by
  have hmg := (mul_pos hD hg).trans_le (hbound g)
  have ht := hbound (m g • f + (-m f) • g)
  rw [hmadd, hmsmul, hmsmul, show m g * m f + -m f * m g = 0 by ring,
    zero_pow (by decide : 2 ≠ 0), pairing_sq B hsym hadd hsmul] at ht
  have hq := nonpos_of_mul_nonpos_right ht hD
  apply le_of_mul_le_mul_left _ hmg
  linarith only [mul_nonpos_of_nonneg_of_nonpos hg.le hq,
    sq_nonneg (m f * B g g - m g * B f g)]

/-- Choosing weights z and y gives the estimate when both are positive.
If either vanishes, testing an unbalanced pair of weights forces x ≤ 0. -/
private theorem two_of_weighted_sq {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ a b : ℝ, 2 * a * b * x ≤ (a * y + b * z) ^ 2) :
    x ≤ 2 * y * z := by
  by_contra! hlt
  have hx : 0 < x := lt_of_le_of_lt (by positivity) hlt
  rcases hy.eq_or_lt with e | hy
  · subst y
    linarith only [h (z ^ 2 + 1) x, sq_pos_of_pos hx, sq_nonneg (x * z)]
  rcases hz.eq_or_lt with e | hz
  · subst z
    linarith only [h x (y ^ 2 + 1), sq_pos_of_pos hx, sq_nonneg (x * y)]
  have he := mul_lt_mul_of_pos_left hlt (show 0 < 2 * y * z by positivity)
  linarith only [he, h z y]

include hsym hadd hsmul in
/-- The three-pairing inequalities of Chan and Pak, (1.18) and (1.19), in
product form. All six pairings may vanish. -/
theorem correlation_three_algebra
    (hhyp : ∀ f g, 0 < B g g → B f f * B g g ≤ (B f g) ^ 2)
    (f g h : X → ℝ) (hff : 0 ≤ B f f) (hgg : 0 ≤ B g g) (hhh : 0 ≤ B h h)
    (hfg : 0 ≤ B f g) (hfh : 0 ≤ B f h) (hgh : 0 ≤ B g h) :
    B h h * B f g ≤ 2 * B f h * B g h ∧
      (B h h * B f g ≤ B f h * B g h ∨
       B g g * B f h ≤ B f g * B g h ∨
       B f f * B g h ≤ B f g * B f h) := by
  rcases hhh.eq_or_lt with he | hhh
  · rw [← he, zero_mul]
    exact ⟨by positivity, Or.inl (by positivity)⟩
  constructor
  · refine two_of_weighted_sq hfh hgh fun a b => ?_
    have hq := hhyp (a • f + b • g) h hhh
    rw [pairing_sq B hsym hadd hsmul, hadd, hsmul, hsmul] at hq
    linarith only [hq, mul_nonneg (mul_nonneg (sq_nonneg a) hff) hhh.le,
      mul_nonneg (mul_nonneg (sq_nonneg b) hgg) hhh.le]
  · by_cases h₁ : B h h * B f g ≤ B f h * B g h
    · exact Or.inl h₁
    refine Or.inr (Or.inl ?_)
    by_contra! h₂
    have hp := (mul_nonneg hfg hgh).trans_lt h₂
    linarith only [mul_lt_mul_of_pos_left (lt_of_not_ge h₁) hp,
      mul_le_mul_of_nonneg_right h₂.le (mul_nonneg hfh hgh),
      mul_le_mul_of_nonneg_right (hhyp g h hhh) (mul_nonneg hfg hfh)]

end TopComb.PosetSorting
