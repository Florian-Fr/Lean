module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Chords of a circle as zero sets of affine functions

For two angles `s` and `t` the affine function
`chordFun c r s t p = ⟪(cos ((s + t) / 2), sin ((s + t) / 2)), p - c⟫ - r * cos ((t - s) / 2)` on
the plane vanishes at the points with the angles `s` and `t` of the circle with center `c` and
radius `r`. If the two points agree, its zero set is the tangent line, so that the function
describes a line for all `s` and `t`, and it depends continuously on `s`, `t` and `p`.

## Main results

* `chordFun_add_two_pi`: exchanging the end points of the chord reverses the sign.
* `chordFun_nonpos_of_le`: two chords with a common end point do not cross inside the disk, in
  terms of signs.
* `not_alternating_signs`: three chords with normals in cyclic order cannot take both the signs
  `(+, -, +)` and the signs `(-, +, -)`.

These are used for the line transversal theorems of D. McGinnis and S. Zerbib, arXiv:2103.05565.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace TopComb.LineTransversals

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point `(cos t, sin t)` of the unit circle. -/
def circlePoint (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]

@[simp] theorem circlePoint_zero (t : ℝ) : circlePoint t 0 = Real.cos t := rfl

@[simp] theorem circlePoint_one (t : ℝ) : circlePoint t 1 = Real.sin t := rfl

theorem inner_circlePoint (t : ℝ) (p : Plane) :
    ⟪circlePoint t, p⟫ = Real.cos t * p 0 + Real.sin t * p 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem circlePoint_ne_zero (t : ℝ) : circlePoint t ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_circlePoint]
  exact one_ne_zero

@[fun_prop] theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

/-- The affine function whose zero set is the line through the points with the angles `s` and `t`
of the circle with center `c` and radius `r`, or the tangent if the two points agree. -/
def chordFun (c : Plane) (r s t : ℝ) (p : Plane) : ℝ :=
  ⟪circlePoint ((s + t) / 2), p - c⟫ - r * Real.cos ((t - s) / 2)

theorem chordFun_eq (c : Plane) (r s t : ℝ) (p : Plane) :
    chordFun c r s t p = Real.cos ((s + t) / 2) * (p 0 - c 0) +
      Real.sin ((s + t) / 2) * (p 1 - c 1) - r * Real.cos ((t - s) / 2) := by
  simp [chordFun, inner_circlePoint]

theorem chordFun_eq_zero_iff (c : Plane) (r s t : ℝ) (p : Plane) :
    chordFun c r s t p = 0 ↔ ⟪circlePoint ((s + t) / 2), p⟫ =
      ⟪circlePoint ((s + t) / 2), c⟫ + r * Real.cos ((t - s) / 2) := by
  rw [chordFun, inner_sub_right]
  constructor <;> intro h <;> linarith

@[fun_prop] theorem _root_.Continuous.chordFun {X : Type*} [TopologicalSpace X] {c : Plane} {r : ℝ}
    {s t : X → ℝ} {p : X → Plane} (hs : Continuous s) (ht : Continuous t) (hp : Continuous p) :
    Continuous fun x => TopComb.LineTransversals.chordFun c r (s x) (t x) (p x) := by
  unfold TopComb.LineTransversals.chordFun
  fun_prop

theorem convex_chordFun_pos (c : Plane) (r s t : ℝ) : Convex ℝ {p | 0 < chordFun c r s t p} := by
  have h : {p | 0 < chordFun c r s t p} = {p | ⟪circlePoint ((s + t) / 2), c⟫ +
      r * Real.cos ((t - s) / 2) < ⟪circlePoint ((s + t) / 2), p⟫} := by
    ext p
    simp only [mem_ofPred_eq, chordFun, inner_sub_right]
    constructor <;> intro h <;> linarith
  rw [h]
  exact convex_halfSpace_gt (innerₛₗ ℝ (circlePoint ((s + t) / 2))).isLinear _

theorem convex_chordFun_neg (c : Plane) (r s t : ℝ) : Convex ℝ {p | chordFun c r s t p < 0} := by
  have h : {p | chordFun c r s t p < 0} = {p | ⟪circlePoint ((s + t) / 2), p⟫ <
      ⟪circlePoint ((s + t) / 2), c⟫ + r * Real.cos ((t - s) / 2)} := by
    ext p
    simp only [mem_ofPred_eq, chordFun, inner_sub_right]
    constructor <;> intro h <;> linarith
  rw [h]
  exact convex_halfSpace_lt (innerₛₗ ℝ (circlePoint ((s + t) / 2))).isLinear _

/-- The chord contains the point with the angle `s`. -/
theorem chordFun_left (c : Plane) (r s t : ℝ) :
    chordFun c r s t (c + r • circlePoint s) = 0 := by
  rw [chordFun_eq, show (t - s) / 2 = (s + t) / 2 - s by ring, Real.cos_sub]
  simp
  ring

/-- Exchanging the two end points of a chord reverses the sign. -/
theorem chordFun_add_two_pi (c : Plane) (r s t : ℝ) (p : Plane) :
    chordFun c r t (s + 2 * Real.pi) p = -chordFun c r s t p := by
  rw [chordFun_eq, chordFun_eq,
    show (t + (s + 2 * Real.pi)) / 2 = (s + t) / 2 + Real.pi by ring,
    show (s + 2 * Real.pi - t) / 2 = Real.pi - (t - s) / 2 by ring, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_sub]
  ring

/-- For `b ≤ s ≤ t ≤ b + 2π`, a point of the open disk on the negative side of the chord with the
angles `b` and `t` is not on the positive side of the chord with the angles `b` and `s`. -/
theorem chordFun_nonpos_of_le {c : Plane} {r b s t : ℝ} {p : Plane} (hp : p ∈ ball c r)
    (hbs : b ≤ s) (hst : s ≤ t) (htb : t ≤ b + 2 * Real.pi) (ht : chordFun c r b t p < 0) :
    chordFun c r b s p ≤ 0 := by
  by_contra! hs
  have key : ∀ a, chordFun c r b a p = ⟪circlePoint (b + Real.pi / 2), p - c⟫ *
      Real.sin ((a - b) / 2) - (r - ⟪circlePoint b, p - c⟫) * Real.cos ((a - b) / 2) := by
    intro a
    rw [chordFun, show (b + a) / 2 = b + (a - b) / 2 by ring, inner_circlePoint,
      inner_circlePoint, inner_circlePoint, Real.cos_add, Real.sin_add, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    ring
  have hq : 0 < r - ⟪circlePoint b, p - c⟫ := by
    have h1 := real_inner_le_norm (circlePoint b) (p - c)
    rw [norm_circlePoint, one_mul] at h1
    rw [mem_ball_iff_norm] at hp
    linarith
  rw [key] at hs ht
  set q := r - ⟪circlePoint b, p - c⟫
  set w := ⟪circlePoint (b + Real.pi / 2), p - c⟫
  have h1 : 0 ≤ Real.sin ((s - b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ Real.sin ((t - b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : 0 ≤ Real.sin ((t - b) / 2 - (s - b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h3
  have h4 := mul_nonneg hq.le h3
  rcases h1.eq_or_lt with h | h
  · have h0 : (s - b) / 2 = 0 ∨ (s - b) / 2 = Real.pi := by
      rcases (show (s - b) / 2 ≤ Real.pi by linarith).eq_or_lt with h' | h'
      · exact Or.inr h'
      · exact Or.inl ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h').1 h.symm)
    rcases h0 with h0 | h0
    · rw [h0] at hs
      simp at hs
      linarith
    · have h5 : (t - b) / 2 = Real.pi := by linarith
      rw [h5] at ht
      simp at ht
      linarith
  · nlinarith [mul_lt_mul_of_pos_right ht h, mul_nonneg hs.le h2]

/-- For three chords whose normals have the angles `m₁ ≤ m₂ ≤ m₃ ≤ m₁ + π`, the signs `(+, -, +)`
at one point and the signs `(-, +, -)` at another point exclude each other. -/
theorem not_alternating_signs {c : Plane} {r s₁ t₁ s₂ t₂ s₃ t₃ : ℝ} {p q : Plane}
    (h₁₂ : s₁ + t₁ ≤ s₂ + t₂) (h₂₃ : s₂ + t₂ ≤ s₃ + t₃) (h₃₁ : s₃ + t₃ ≤ s₁ + t₁ + 2 * Real.pi)
    (hp₁ : 0 < chordFun c r s₁ t₁ p) (hp₂ : chordFun c r s₂ t₂ p < 0)
    (hp₃ : 0 < chordFun c r s₃ t₃ p) (hq₁ : chordFun c r s₁ t₁ q < 0)
    (hq₂ : 0 < chordFun c r s₂ t₂ q) (hq₃ : chordFun c r s₃ t₃ q < 0) : False := by
  have h1 := sub_pos.2 (hq₁.trans hp₁)
  have h2 := sub_neg.2 (hp₂.trans hq₂)
  have h3 := sub_pos.2 (hq₃.trans hp₃)
  simp only [chordFun_eq] at h1 h2 h3
  set m₁ := (s₁ + t₁) / 2 with hm₁
  set m₂ := (s₂ + t₂) / 2 with hm₂
  set m₃ := (s₃ + t₃) / 2 with hm₃
  set v := p 0 - q 0 with hv
  set w := p 1 - q 1 with hw
  replace h1 : 0 < Real.cos m₁ * v + Real.sin m₁ * w := by rw [hv, hw]; linarith
  replace h2 : Real.cos m₂ * v + Real.sin m₂ * w < 0 := by rw [hv, hw]; linarith
  replace h3 : 0 < Real.cos m₃ * v + Real.sin m₃ * w := by rw [hv, hw]; linarith
  have hc : Real.sin (m₃ - m₁) * (Real.cos m₂ * v + Real.sin m₂ * w) =
      Real.sin (m₃ - m₂) * (Real.cos m₁ * v + Real.sin m₁ * w) +
        Real.sin (m₂ - m₁) * (Real.cos m₃ * v + Real.sin m₃ * w) := by
    simp only [Real.sin_sub]
    ring
  have a1 : 0 ≤ Real.sin (m₃ - m₂) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have a2 : 0 ≤ Real.sin (m₂ - m₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have b := add_nonneg (mul_nonneg a1 h1.le) (mul_nonneg a2 h3.le)
  rcases (show m₁ ≤ m₃ by linarith).eq_or_lt with h | h
  · have : m₂ = m₁ := by linarith
    rw [this] at h2
    linarith
  · rcases (show m₃ ≤ m₁ + Real.pi by linarith).eq_or_lt with h' | h'
    · rw [h', Real.cos_add_pi, Real.sin_add_pi] at h3
      linarith
    · have := Real.sin_pos_of_pos_of_lt_pi (x := m₃ - m₁) (by linarith) (by linarith)
      linarith [mul_neg_of_pos_of_neg this h2]

end TopComb.LineTransversals
