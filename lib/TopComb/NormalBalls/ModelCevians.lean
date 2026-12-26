module

public import TopComb.LengthSpaces.AlexandrovLemma
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Cevians of a triangle in the model plane

For a triangle in the plane of curvature `κ` with sides `a`, `p + q`, `b` the number
`cevianDist κ a b p q` is the distance from the vertex between `a` and `b` to the point that divides
the opposite side into parts of the lengths `p` and `q`. This file contains the facts on these
numbers that are used for the case of equality in the triangle comparison.

* `IsModelTriangle.cevianDist_cevianDist`: the cevian of a part of a triangle is a cevian of the
  triangle.
* `IsModelTriangle.eq_and_eq_of_cevianDist_le`: the cevian is strictly increasing in both sides.
* `IsModelTriangle.compAngle_add_compAngle_eq`: a cevian divides the angle at the apex into two
  angles with sum the whole angle.
* `hasDerivAt_hav`: the derivative of `hav κ` is half of `curvatureSine κ`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces

namespace TopComb.LengthSpaces

variable {κ a b p q r : ℝ}

theorem hasDerivAt_hav (κ t : ℝ) : HasDerivAt (hav κ) (curvatureSine κ t / 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => curvatureSine κ (s / 2)) (curvatureCosine κ (t / 2) * (1 / 2))
      t := (hasDerivAt_curvatureSine κ (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
  have h2 := h1.pow 2
  have h3 : curvatureSine κ t = 2 * (curvatureSine κ (t / 2) * curvatureCosine κ (t / 2)) := by
    conv_lhs => rw [show t = t / 2 + t / 2 by ring, sn_add]
    ring
  refine h2.congr_deriv ?_
  rw [h3]
  push_cast
  ring

/-- The two diagonals of a quadrilateral that is made of two triangles with a common side. -/
private theorem diagonal_eq (h₁ : IsModelTriangle κ a r p) (h₂ : IsModelTriangle κ b r q)
    (ha : 0 < a)
    (hb : 0 < b) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) :
    2 * hav κ a + 2 * hav κ b - 4 * κ * hav κ a * hav κ b - curvatureSine κ a * curvatureSine κ b *
        cos (compAngle κ a r p + compAngle κ b r q) =
      2 * hav κ p + 2 * hav κ q - 4 * κ * hav κ p * hav κ q - curvatureSine κ p *
      curvatureSine κ q *
        cos (compAngle κ p r a + compAngle κ q r b) := by
  have c1 := h₁.sn_mul_cos_compAngle ha hr hp
  have c2 := h₂.sn_mul_cos_compAngle hb hr hq
  have s1 := h₁.sn_mul_sin_compAngle ha hr hp
  have s2 := h₂.sn_mul_sin_compAngle hb hr hq
  have e1 := h₁.two_mul_hav ha hr
  have e2 := h₂.two_mul_hav hb hr
  have sr := sn_sq_eq κ r
  have e3 : curvatureSine κ p * curvatureSine κ q * cos (compAngle κ p r a + compAngle κ q r b) =
      (curvatureSine κ p * cos (compAngle κ p r a)) *
      (curvatureSine κ q * cos (compAngle κ q r b)) -
      (curvatureSine κ p * sin (compAngle κ p r a)) *
      (curvatureSine κ q * sin (compAngle κ q r b)) := by
    rw [cos_add]; ring
  rw [e3, c1, c2, s1, s2, cos_add]
  have e1' : hav κ p = (2 * hav κ a + 2 * hav κ r - 4 * κ * hav κ a * hav κ r -
      curvatureSine κ a * curvatureSine κ r * cos (compAngle κ a r p)) / 2 := by linarith
  have e2' : hav κ q = (2 * hav κ b + 2 * hav κ r - 4 * κ * hav κ b * hav κ r -
      curvatureSine κ b * curvatureSine κ r * cos (compAngle κ b r q)) / 2 := by linarith
  rw [e1', e2', cs_eq_one_sub κ a, cs_eq_one_sub κ b, cs_eq_one_sub κ r]
  linear_combination ((1 - 2 * κ * hav κ a) * (1 - 2 * κ * hav κ b) + κ *
  (curvatureSine κ a * cos (compAngle κ a r p)) *
    (curvatureSine κ b * cos (compAngle κ b r q))) * sr

namespace IsModelTriangle

/-- The second part of a triangle that is divided by a cevian. -/
theorem cevian_right (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsModelTriangle κ (cevianDist κ a b p q) q b := by
  rw [h.cevianDist_swap hp hq]
  have h' : IsModelTriangle κ b (q + p) a := by rw [add_comm]; exact h.rotate.swap
  exact h'.cevian_left hq hp

/-- **A cevian of a part of a triangle is a cevian of the triangle.** The side opposite to the apex
is divided into three parts `p`, `q`, `r`. -/
theorem cevianDist_cevianDist (h : IsModelTriangle κ a (p + (q + r)) b) (hp : 0 ≤ p) (hq : 0 < q)
    (hr : 0 ≤ r) :
    cevianDist κ (cevianDist κ a b p (q + r)) b q r = cevianDist κ a b (p + q) r := by
  have hqr : 0 < q + r := by linarith
  have h' : IsModelTriangle κ a (p + q + r) b := by rwa [add_assoc]
  have h1 := h.cevian_right hp hqr.le
  have s1 : 0 < curvatureSine κ (q + r) := h1.sn_pos₂ hqr
  have s2 : 0 < curvatureSine κ (p + (q + r)) := h.sn_pos₂ (by linarith)
  rcases eq_or_ne κ 0 with rfl | hκ
  · have e1 := h.stewart hp hqr.le
    have e2 := h1.stewart hq.le hr
    have e3 := h'.stewart (by linarith) hr
    simp only [curvatureSine_zero_left, hav_zero_left] at e1 e2 e3
    have hL : 0 < p + (q + r) := by linarith
    refine (pow_left_inj₀ (cevianDist_nonneg _ _ _ _ _) (cevianDist_nonneg _ _ _ _ _)
      two_ne_zero).1 ?_
    refine mul_left_cancel₀ (mul_pos hqr hL).ne' ?_
    linear_combination 4 * (p + (q + r)) * e2 + 4 * r * e1 - 4 * (q + r) * e3
  · have e1 := h.stewart_cs hp hqr.le
    have e2 := h1.stewart_cs hq.le hr
    have e3 := h'.stewart_cs (by linarith) hr
    refine eq_of_cs_eq hκ (cevianDist_nonneg _ _ _ _ _) (cevianDist_nonneg _ _ _ _ _)
      (sqrt_mul_cevianDist_le _ _ _ _ _) (sqrt_mul_cevianDist_le _ _ _ _ _) ?_
    refine mul_left_cancel₀ (mul_pos s1 s2).ne' ?_
    have e4 : curvatureSine κ r * curvatureSine κ p + curvatureSine κ q *
        curvatureSine κ (p + (q + r)) = curvatureSine κ (q + r) * curvatureSine κ (p + q) := by
      have c := curvatureCosine_sq_add_mul_curvatureSine_sq κ q
      rw [sn_add, sn_add κ q r, sn_add κ p q, cs_add]
      linear_combination curvatureSine κ r * curvatureSine κ p * (-1) * c
    rw [add_assoc] at e3
    linear_combination curvatureSine κ (p + (q + r)) * e2 + curvatureSine κ r * e1 -
      curvatureSine κ (q + r) * e3 + curvatureCosine κ b * e4

/-- **The cevian is strictly increasing in both sides**: if two triangles have the same divided side
`p + q`, the sides of the first are at most those of the second, and the cevian of the second is at
most the cevian of the first, then the sides are equal. -/
theorem eq_and_eq_of_cevianDist_le {a' b' : ℝ} (h : IsModelTriangle κ a (p + q) b)
    (h' : IsModelTriangle κ a' (p + q) b') (hp : 0 < p) (hq : 0 < q) (ha : a ≤ a') (hb : b ≤ b')
    (hc : cevianDist κ a' b' p q ≤ cevianDist κ a b p q) : a = a' ∧ b = b' := by
  have e1 := h.stewart hp.le hq.le
  have e2 := h'.stewart hp.le hq.le
  have s0 : 0 < curvatureSine κ (p + q) := h.sn_pos₂ (by linarith)
  have sp : 0 < curvatureSine κ p := sn_pos hp (h.lt_left hq.le)
  have sq : 0 < curvatureSine κ q := sn_pos hq (h.lt_right hp.le)
  have m1 := hav_le_hav h.nonneg₁ ha h'.lt₁.le
  have m2 := hav_le_hav h.nonneg₃ hb h'.lt₃.le
  have m3 := hav_le_hav (cevianDist_nonneg _ _ _ _ _) hc (sqrt_mul_cevianDist_le κ _ _ _ _)
  have m4 := mul_le_mul_of_nonneg_left m3 s0.le
  have m5 := mul_le_mul_of_nonneg_left m1 sq.le
  have m6 := mul_le_mul_of_nonneg_left m2 sp.le
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · refine (hav_le_hav_iff h'.nonneg₁ h.nonneg₁ h'.lt₁.le h.lt₁.le).1 ?_
    exact le_of_mul_le_mul_left (by linarith) sq
  · refine (hav_le_hav_iff h'.nonneg₃ h.nonneg₃ h'.lt₃.le h.lt₃.le).1 ?_
    exact le_of_mul_le_mul_left (by linarith) sp

/-- At the foot of a cevian the two angles have the sum `π`. -/
theorem compAngle_foot_add (h : IsModelTriangle κ a (p + q) b) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < cevianDist κ a b p q) :
    compAngle κ (cevianDist κ a b p q) p a + compAngle κ (cevianDist κ a b p q) q b = π :=
  le_antisymm
    ((cevianDist_le_iff_le_pi h hp hq hr (h.cevian_left hp.le hq.le)
      (h.cevian_right hp.le hq.le)).1 le_rfl)
    ((le_cevianDist_iff_pi_le h hp hq hr (h.cevian_left hp.le hq.le)
      (h.cevian_right hp.le hq.le)).1 le_rfl)

/-- The cotangent form of the relation between a cevian of length `r` and the sides `a`, `b` of a
triangle: `sin (α + β) cot r = sin β cot a + sin α cot b`, multiplied by the sines of the lengths,
where `α` and `β` are the parts of the angle at the apex. -/
theorem cevian_cotangent (h : IsModelTriangle κ a (p + q) b) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < cevianDist κ a b p q) :
    curvatureSine κ a * curvatureSine κ b * curvatureCosine κ (cevianDist κ a b p q) *
        sin (compAngle κ a (cevianDist κ a b p q) p + compAngle κ b (cevianDist κ a b p q) q) =
      curvatureSine κ (cevianDist κ a b p q) *
        (curvatureCosine κ a * curvatureSine κ b * sin (compAngle κ b (cevianDist κ a b p q) q) +
          curvatureCosine κ b * curvatureSine κ a *
            sin (compAngle κ a (cevianDist κ a b p q) p)) := by
  set r := cevianDist κ a b p q with hrdef
  have h1 : IsModelTriangle κ a r p := (h.cevian_left hp.le hq.le).rotate.rotate
  have h2 : IsModelTriangle κ b r q := (h.cevian_right hp.le hq.le).rotate.rotate
  have hf : compAngle κ p r a + compAngle κ q r b = π := by
    rw [compAngle_comm κ p, compAngle_comm κ q]; exact h.compAngle_foot_add hp hq hr
  have c1 := h1.sn_mul_cos_compAngle ha hr hp
  have s1 := h1.sn_mul_sin_compAngle ha hr hp
  have c2 := h2.sn_mul_cos_compAngle hb hr hq
  have s2 := h2.sn_mul_sin_compAngle hb hr hq
  rw [show compAngle κ q r b = π - compAngle κ p r a by linarith, cos_pi_sub] at c2
  rw [show compAngle κ q r b = π - compAngle κ p r a by linarith, sin_pi_sub] at s2
  rw [sin_add]
  linear_combination (curvatureSine κ q * sin (compAngle κ p r a)) * c1 +
    (curvatureSine κ p * sin (compAngle κ p r a)) * c2 +
    (curvatureCosine κ a * curvatureSine κ r - curvatureSine κ a * curvatureCosine κ r *
      cos (compAngle κ a r p)) * s2 +
    (curvatureCosine κ b * curvatureSine κ r - curvatureSine κ b * curvatureCosine κ r *
      cos (compAngle κ b r q)) * s1

/-- **A cevian divides the angle at the apex** into two angles whose sum is the whole angle. -/
theorem compAngle_add_compAngle_eq (h : IsModelTriangle κ a (p + q) b) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < cevianDist κ a b p q) :
    compAngle κ a (cevianDist κ a b p q) p + compAngle κ b (cevianDist κ a b p q) q =
      compAngle κ a b (p + q) := by
  set r := cevianDist κ a b p q with hrdef
  have h1 : IsModelTriangle κ a r p := (h.cevian_left hp.le hq.le).rotate.rotate
  have h2 : IsModelTriangle κ b r q := (h.cevian_right hp.le hq.le).rotate.rotate
  have h3 : IsModelTriangle κ a b (p + q) := h.rotate.rotate.swap
  have hf : compAngle κ p r a + compAngle κ q r b = π := by
    rw [compAngle_comm κ p, compAngle_comm κ q]; exact h.compAngle_foot_add hp hq hr
  have hle := compAngle_add_compAngle_le h1 h2 h3 ha hb hr hp hq hf.ge
  have hsum := hle.trans (compAngle_le_pi _ _ _ _)
  refine injOn_cos ⟨add_nonneg (compAngle_nonneg _ _ _ _) (compAngle_nonneg _ _ _ _), hsum⟩
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩ ?_
  have sa : 0 < curvatureSine κ a := h.sn_pos₁ ha
  have sb : 0 < curvatureSine κ b := h3.sn_pos₂ hb
  have e := diagonal_eq h1 h2 ha hb hr hp hq
  rw [hf, cos_pi] at e
  have e3 := h3.two_mul_hav ha hb
  have e4 := hav_add_add_hav_sub κ p q
  have e5 := hav_add_sub_hav_sub κ p q
  refine mul_left_cancel₀ (mul_pos sa sb).ne' ?_
  linear_combination e4 + e5 - e - e3

end IsModelTriangle

end TopComb.LengthSpaces
