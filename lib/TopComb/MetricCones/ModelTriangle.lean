module

public import TopComb.LengthSpaces.ComparisonAngle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The third side of a triangle in the model planes

For real numbers `κ`, `r`, `s`, `θ` let `sideDist κ r s θ` be the length of the side opposite the
angle `θ` in a triangle with sides `r` and `s` at this angle, in the plane of constant curvature
`κ`. It is given by the law of cosines in the form

`hav D = hav (r - s) + sn r * sn s * sin (θ / 2) ^ 2`,

which holds for all `κ`; no model of the plane is chosen. The main result is the triangle inequality
`sideDist_triangle`: if `γ ≤ α + β` and the angles lie in `[0, π]`, then

`sideDist κ r t γ ≤ sideDist κ r s α + sideDist κ s t β`.

It is the triangle inequality for cones. For `α + β ≤ π` the proof is the identity `gram_identity`:
the difference of the squares that have to be compared is the square of a determinant. The case
`π < α + β` follows, since `sideDist` is increasing in the angle.

## Main results

* `cs_sideDist`, `sideDist_zero_curvature_sq`: the law of cosines for `κ ≠ 0` and for `κ = 0`.
* `sideDist_le_sideDist`, `continuous_sideDist`: monotonicity in the angle, continuity.
* `compAngle_sideDist`, `sideDist_compAngle`: `sideDist κ r s` is inverse to `compAngle κ r s`.
* `sideDist_pi`, `sideDist_pi_of_pi_le`: for the angle `π` the length is `r + s`, or
  `2π / √κ - r - s`.
* `sideDist_le_sum`: broken lines, the inequality behind the length of curves in cones.
* `sideDist_reflect`, `sideDist_div_sq_mul`: exchange of the poles, scaling.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces

noncomputable section

namespace TopComb.MetricCones

variable {κ r s t θ α β : ℝ}

/-- The third side of the triangle with sides `r`, `s` and angle `θ` between them, in the plane of
constant curvature `κ`. -/
def sideDist (κ r s θ : ℝ) : ℝ :=
  havInv κ (hav κ (r - s) + curvatureSine κ r * curvatureSine κ s * sin (θ / 2) ^ 2)

theorem sideDist_nonneg (κ r s θ : ℝ) : 0 ≤ sideDist κ r s θ := havInv_nonneg _ _

theorem sqrt_mul_sideDist_le (κ r s θ : ℝ) : √κ * sideDist κ r s θ ≤ π := sqrt_mul_havInv_le _ _

theorem sideDist_comm (κ r s θ : ℝ) : sideDist κ r s θ = sideDist κ s r θ := by
  rw [sideDist, sideDist, hav_sub_comm, mul_comm (curvatureSine κ r)]

/-- The function `havInv κ` is continuous. -/
theorem continuous_havInv (κ : ℝ) : Continuous (havInv κ) := by
  unfold havInv
  split_ifs
  · exact continuous_const.mul ((continuous_arcsin.comp
      (continuous_const.mul continuous_sqrt)).div_const _)
  · exact continuous_const.mul continuous_sqrt
  · exact continuous_const.mul ((continuous_arsinh.comp
      (continuous_const.mul continuous_sqrt)).div_const _)

/-- The third side depends continuously on the two sides and the angle. -/
theorem _root_.Continuous.sideDist {T : Type*} [TopologicalSpace T] {a b c : T → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (κ : ℝ) :
    Continuous fun t => sideDist κ (a t) (b t) (c t) := by
  have h := (contDiff_curvatureSine κ).continuous
  have h1 : Continuous fun t => hav κ (a t - b t) := (continuous_hav κ).comp' (ha.sub hb)
  have h2 : Continuous fun t => sin (c t / 2) ^ 2 :=
    (continuous_sin.comp' (hc.div_const 2)).pow 2
  have h3 : Continuous fun t => hav κ (a t - b t) +
      curvatureSine κ (a t) * curvatureSine κ (b t) * sin (c t / 2) ^ 2 :=
    h1.add (((h.comp' ha).mul (h.comp' hb)).mul h2)
  exact (continuous_havInv κ).comp' h3

theorem continuous_sideDist (κ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ => sideDist κ p.1 p.2.1 p.2.2 :=
  Continuous.sideDist (by fun_prop) (by fun_prop) (by fun_prop) κ

/-! ### The law of cosines -/

section Range

variable (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)

include hr hr' hs hs'

private theorem sn_mul_sn_nonneg : 0 ≤ curvatureSine κ r * curvatureSine κ s :=
  mul_nonneg (sn_nonneg hr hr') (sn_nonneg hs hs')

theorem hav_sideDist (θ : ℝ) : hav κ (sideDist κ r s θ) =
    hav κ (r - s) + curvatureSine κ r * curvatureSine κ s * sin (θ / 2) ^ 2 := by
  have h0 := sn_mul_sn_nonneg hr hr' hs hs'
  have h1 : 0 ≤ sin (θ / 2) ^ 2 := sq_nonneg _
  have h2 := sin_sq_le_one (θ / 2)
  have h3 := hav_nonneg κ (r - s)
  refine hav_havInv (add_nonneg h3 (mul_nonneg h0 h1)) ?_
  rcases le_or_gt κ 0 with hκ | hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg hκ (add_nonneg h3 (mul_nonneg h0 h1))).trans zero_le_one
  · have h4 := mul_hav κ (r - s)
    have h5 := mul_hav κ (r + s)
    have h6 := hav_add_sub_hav_sub κ r s
    have h7 : κ * hav κ (r - s) ≤ 1 := by
      rw [h4, curvatureCosine_of_pos hκ]; linarith [neg_one_le_cos (√κ * (r - s))]
    have h8 : κ * hav κ (r + s) ≤ 1 := by
      rw [h5, curvatureCosine_of_pos hκ]; linarith [neg_one_le_cos (√κ * (r + s))]
    rw [← h6]
    nlinarith

/-- **The law of cosines** for all `κ`. For `κ = 0` it has no content; see
`sideDist_zero_curvature_sq`. -/
theorem cs_sideDist (θ : ℝ) : curvatureCosine κ (sideDist κ r s θ) =
    curvatureCosine κ r * curvatureCosine κ s +
      κ * (curvatureSine κ r * curvatureSine κ s) * cos θ := by
  have h1 := mul_hav κ (sideDist κ r s θ)
  have h2 := mul_hav κ (r - s)
  rw [hav_sideDist hr hr' hs hs'] at h1
  have h3 := cs_sub κ r s
  have h4 : sin (θ / 2) ^ 2 = 1 / 2 - cos θ / 2 := by
    rw [sin_sq_eq_half_sub, mul_div_cancel₀ θ two_ne_zero]
  rw [h4] at h1
  linear_combination 2 * h1 - 2 * h2 + h3

/-- The third side increases with the angle. -/
theorem sideDist_le_sideDist (h0 : 0 ≤ α) (h : α ≤ β) (hπ : β ≤ π) :
    sideDist κ r s α ≤ sideDist κ r s β := by
  rw [← hav_le_hav_iff (sideDist_nonneg _ _ _ _) (sideDist_nonneg _ _ _ _)
    (sqrt_mul_sideDist_le _ _ _ _) (sqrt_mul_sideDist_le _ _ _ _), hav_sideDist hr hr' hs hs',
    hav_sideDist hr hr' hs hs']
  have := sin_le_sin_of_le_of_le_pi_div_two (x := α / 2) (y := β / 2) (by linarith [pi_pos])
    (by linarith) (by linarith)
  have h1 := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) this 2
  linarith [mul_le_mul_of_nonneg_left h1 (sn_mul_sn_nonneg hr hr' hs hs')]

theorem sideDist_eq_iff_hav {d : ℝ} (hd : 0 ≤ d) (hd' : √κ * d ≤ π) : sideDist κ r s θ = d ↔
    hav κ (r - s) + curvatureSine κ r * curvatureSine κ s * sin (θ / 2) ^ 2 = hav κ d := by
  rw [← hav_sideDist hr hr' hs hs']
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact le_antisymm ((hav_le_hav_iff (sideDist_nonneg _ _ _ _) hd (sqrt_mul_sideDist_le _ _ _ _)
    hd').1 h.le) ((hav_le_hav_iff hd (sideDist_nonneg _ _ _ _) hd'
    (sqrt_mul_sideDist_le _ _ _ _)).1 h.ge)

private theorem sqrt_mul_abs_sub_le : √κ * |r - s| ≤ π := by
  have := sqrt_nonneg κ
  rcases abs_cases (r - s) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

theorem abs_sub_le_sideDist (θ : ℝ) : |r - s| ≤ sideDist κ r s θ := by
  rw [← hav_le_hav_iff (abs_nonneg _) (sideDist_nonneg _ _ _ _)
    (sqrt_mul_abs_sub_le hr hr' hs hs') (sqrt_mul_sideDist_le _ _ _ _), hav_abs,
    hav_sideDist hr hr' hs hs']
  exact le_add_of_nonneg_right (mul_nonneg (sn_mul_sn_nonneg hr hr' hs hs') (sq_nonneg _))

/-- For the angle `0`, or if one of the sides is `0` or `π / √κ`, the third side is `|r - s|`. -/
theorem sideDist_of_mul_eq_zero
    (h : curvatureSine κ r * curvatureSine κ s * sin (θ / 2) ^ 2 = 0) :
    sideDist κ r s θ = |r - s| := by
  rw [sideDist_eq_iff_hav hr hr' hs hs' (abs_nonneg _) (sqrt_mul_abs_sub_le hr hr' hs hs'), hav_abs,
    h, add_zero]

theorem sideDist_eq_abs_sub_iff : sideDist κ r s θ = |r - s| ↔
    curvatureSine κ r * curvatureSine κ s * sin (θ / 2) ^ 2 = 0 := by
  rw [sideDist_eq_iff_hav hr hr' hs hs' (abs_nonneg _) (sqrt_mul_abs_sub_le hr hr' hs hs'), hav_abs,
    add_eq_left]

/-- For the angle `π` the third side is the sum of the sides, as long as this is at most the
diameter of the model plane. -/
theorem sideDist_pi (h : √κ * (r + s) ≤ π) : sideDist κ r s π = r + s := by
  rw [sideDist_eq_iff_hav hr hr' hs hs' (add_nonneg hr hs) h, sin_pi_div_two, one_pow, mul_one,
    ← hav_add_sub_hav_sub]
  ring

theorem sideDist_le_add (θ : ℝ) : sideDist κ r s θ ≤ r + s := by
  rcases le_total (√κ * (r + s)) π with h | h
  · rw [← hav_le_hav_iff (sideDist_nonneg _ _ _ _) (add_nonneg hr hs) (sqrt_mul_sideDist_le _ _ _ _)
      h, hav_sideDist hr hr' hs hs']
    have := mul_le_mul_of_nonneg_left (sin_sq_le_one (θ / 2)) (sn_mul_sn_nonneg hr hr' hs hs')
    linarith [hav_add_sub_hav_sub κ r s]
  · have h0 : 0 < √κ := by
      by_contra h0
      rw [le_antisymm (not_lt.1 h0) (sqrt_nonneg κ), zero_mul] at h
      exact pi_pos.not_ge h
    exact le_of_mul_le_mul_left ((sqrt_mul_sideDist_le _ _ _ _).trans h) h0

end Range

/-- The law of cosines in the Euclidean plane. -/
theorem sideDist_zero_curvature_sq (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    sideDist 0 r s θ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos θ := by
  have h := hav_sideDist (κ := 0) hr (by simp [pi_pos.le]) hs (by simp [pi_pos.le]) θ
  have h4 : sin (θ / 2) ^ 2 = 1 / 2 - cos θ / 2 := by
    rw [sin_sq_eq_half_sub, mul_div_cancel₀ θ two_ne_zero]
  simp only [hav_zero_left, curvatureSine_zero_left, h4] at h
  linear_combination 4 * h

/-- **The law of cosines on the unit sphere.** -/
theorem cos_sideDist_one (hr : 0 ≤ r) (hr' : r ≤ π) (hs : 0 ≤ s) (hs' : s ≤ π) (θ : ℝ) :
    cos (sideDist 1 r s θ) = cos r * cos s + sin r * sin s * cos θ := by
  have h := cs_sideDist (κ := 1) hr (by simpa) hs (by simpa) θ
  simpa [curvatureCosine_of_pos, curvatureSine_of_pos] using h

/-- **The law of cosines in the hyperbolic plane.** -/
theorem cosh_sideDist_neg_one (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    cosh (sideDist (-1) r s θ) = cosh r * cosh s - sinh r * sinh s * cos θ := by
  have h0 : √(-1 : ℝ) = 0 := sqrt_eq_zero_of_nonpos (by norm_num)
  have h := cs_sideDist (κ := -1) hr (by simp [h0, pi_pos.le]) hs (by simp [h0, pi_pos.le]) θ
  simp only [curvatureCosine_of_neg (neg_one_lt_zero (R := ℝ)),
    curvatureSine_of_neg (neg_one_lt_zero (R := ℝ)), neg_neg, sqrt_one, one_mul, div_one] at h
  linarith

/-! ### The triangle inequality -/

/-- The Gram determinant of three points of the model plane, in polar coordinates. -/
private theorem gram_identity_aux {k s₁ s₂ s₃ c₁ c₂ c₃ x u y v : ℝ} (h₁ : c₁ ^ 2 + k * s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + k * s₂ ^ 2 = 1) (h₃ : c₃ ^ 2 + k * s₃ ^ 2 = 1) (hu : x ^ 2 + u ^ 2 = 1)
    (hv : y ^ 2 + v ^ 2 = 1) :
    (1 - (c₁ * c₂ + k * (s₁ * s₂) * x) ^ 2) * (1 - (c₂ * c₃ + k * (s₂ * s₃) * y) ^ 2) -
        ((c₁ * c₂ + k * (s₁ * s₂) * x) * (c₂ * c₃ + k * (s₂ * s₃) * y) -
          (c₁ * c₃ + k * (s₁ * s₃) * (x * y - u * v))) ^ 2 =
      k ^ 2 * (s₁ * s₂ * c₃ * u + s₂ * s₃ * c₁ * v - s₁ * s₃ * c₂ * (u * y + x * v)) ^ 2 := by
  linear_combination
    (-c₂ ^ 2 * k * s₃ ^ 2 * u ^ 2 * y ^ 2 - 2 * c₂ ^ 2 * k * s₃ ^ 2 * u * v * x * y -
      c₂ ^ 2 * k * s₃ ^ 2 * v ^ 2 * x ^ 2 + 2 * c₂ * c₃ * k * s₂ * s₃ * u ^ 2 * y +
      2 * c₂ * c₃ * k * s₂ * s₃ * x ^ 2 * y - c₃ ^ 2 * k * s₂ ^ 2 * u ^ 2 -
      2 * k ^ 2 * s₂ ^ 2 * s₃ ^ 2 * u * v * x * y + 2 * k ^ 2 * s₂ ^ 2 * s₃ ^ 2 * x ^ 2 * y ^ 2 -
      k * s₂ ^ 2 * x ^ 2 - k * s₃ ^ 2 * u ^ 2 * v ^ 2 + 2 * k * s₃ ^ 2 * u * v * x * y -
      k * s₃ ^ 2 * x ^ 2 * y ^ 2) * h₁ +
    (c₁ ^ 2 * c₃ ^ 2 * u ^ 2 + 2 * c₁ ^ 2 * k * s₃ ^ 2 * u * v * x * y -
      c₁ ^ 2 * k * s₃ ^ 2 * v ^ 2 - 2 * c₁ ^ 2 * k * s₃ ^ 2 * x ^ 2 * y ^ 2 + c₁ ^ 2 * x ^ 2 -
      2 * c₁ * c₃ * k * s₁ * s₃ * u * v + 2 * c₁ * c₃ * k * s₁ * s₃ * x * y - c₃ ^ 2 * u ^ 2 -
      2 * k * s₃ ^ 2 * u * v * x * y + 2 * k * s₃ ^ 2 * x ^ 2 * y ^ 2 - k * s₃ ^ 2 * y ^ 2 -
      x ^ 2) * h₂ +
    (c₁ ^ 2 * c₂ ^ 2 * u ^ 2 * y ^ 2 + c₁ ^ 2 * c₂ ^ 2 * v ^ 2 * x ^ 2 + c₁ ^ 2 * c₂ ^ 2 * v ^ 2 +
      2 * c₁ ^ 2 * c₂ ^ 2 * x ^ 2 * y ^ 2 + c₁ ^ 2 * u ^ 2 * v ^ 2 - c₁ ^ 2 * v ^ 2 -
      c₁ ^ 2 * x ^ 2 * y ^ 2 + 2 * c₁ * c₂ * k * s₁ * s₂ * v ^ 2 * x +
      2 * c₁ * c₂ * k * s₁ * s₂ * x * y ^ 2 - c₂ ^ 2 * u ^ 2 * y ^ 2 - c₂ ^ 2 * v ^ 2 * x ^ 2 -
      2 * c₂ ^ 2 * x ^ 2 * y ^ 2 + c₂ ^ 2 * y ^ 2 - u ^ 2 * v ^ 2 + x ^ 2 * y ^ 2 - y ^ 2) * h₃ +
    (-c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 * y ^ 2 - c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 + c₁ ^ 2 * c₂ ^ 2 * y ^ 2 -
      2 * c₁ ^ 2 * c₂ * c₃ * k * s₂ * s₃ * y - c₁ ^ 2 * c₃ ^ 2 * v ^ 2 + c₁ ^ 2 * c₃ ^ 2 +
      c₁ ^ 2 * v ^ 2 + c₂ ^ 2 * c₃ ^ 2 * y ^ 2 + c₂ ^ 2 * c₃ ^ 2 - c₂ ^ 2 * y ^ 2 +
      2 * c₂ * c₃ * k * s₂ * s₃ * y + c₃ ^ 2 * v ^ 2 - c₃ ^ 2 - v ^ 2) * hu +
    (-c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 * x ^ 2 - c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 + c₁ ^ 2 * c₂ ^ 2 * x ^ 2 +
      c₁ ^ 2 * c₂ ^ 2 + c₁ ^ 2 * c₃ ^ 2 * x ^ 2 - c₁ ^ 2 * x ^ 2 -
      2 * c₁ * c₂ * c₃ ^ 2 * k * s₁ * s₂ * x + 2 * c₁ * c₂ * k * s₁ * s₂ * x +
      c₂ ^ 2 * c₃ ^ 2 * x ^ 2 - c₂ ^ 2 * x ^ 2 - c₃ ^ 2 * x ^ 2 + c₃ ^ 2 + x ^ 2 - 1) * hv

/-- The identity behind the triangle inequality, for all `κ` without division by `κ`: the difference
of the two sides that are compared is a quarter of the square of a determinant. -/
private theorem gram_identity (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (ht : 0 ≤ t) (ht' : √κ * t ≤ π) (α β : ℝ) :
    ∃ W : ℝ, 4 * (hav κ (sideDist κ r s α) * hav κ (sideDist κ s t β) *
        ((1 - κ * hav κ (sideDist κ r s α)) * (1 - κ * hav κ (sideDist κ s t β)))) -
      (hav κ (sideDist κ r t (α + β)) - hav κ (sideDist κ r s α) - hav κ (sideDist κ s t β) +
        2 * κ * (hav κ (sideDist κ r s α) * hav κ (sideDist κ s t β))) ^ 2 = W ^ 2 / 4 := by
  refine ⟨curvatureSine κ r * curvatureSine κ s * curvatureCosine κ t * sin α +
    curvatureSine κ s * curvatureSine κ t * curvatureCosine κ r * sin β -
    curvatureSine κ r * curvatureSine κ t * curvatureCosine κ s *
      (sin α * cos β + cos α * sin β), ?_⟩
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp only [hav_zero_left, sideDist_zero_curvature_sq hr hs, sideDist_zero_curvature_sq hs ht,
      sideDist_zero_curvature_sq hr ht, curvatureSine_zero_left, curvatureCosine_zero_left, cos_add]
    linear_combination
      (-(r ^ 2 * s ^ 2) / 4 + r ^ 2 * s * t * cos β / 2 - r ^ 2 * t ^ 2 * sin β ^ 2 / 4 -
        r ^ 2 * t ^ 2 * cos β ^ 2 / 4) * sin_sq_add_cos_sq α +
      (-(r ^ 2 * t ^ 2) / 4 + r * s * t ^ 2 * cos α / 2 - s ^ 2 * t ^ 2 / 4) *
        sin_sq_add_cos_sq β
  · have hc {a b θ : ℝ} (ha : 0 ≤ a) (ha' : √κ * a ≤ π) (hb : 0 ≤ b) (hb' : √κ * b ≤ π) :
        hav κ (sideDist κ a b θ) = (1 - (curvatureCosine κ a * curvatureCosine κ b +
          κ * (curvatureSine κ a * curvatureSine κ b) * cos θ)) / 2 / κ := by
      rw [hav_eq_div hκ, cs_sideDist ha ha' hb hb']
    rw [hc hr hr' hs hs', hc hs hs' ht ht', hc hr hr' ht ht', cos_add]
    have := gram_identity_aux (curvatureCosine_sq_add_mul_curvatureSine_sq κ r)
      (curvatureCosine_sq_add_mul_curvatureSine_sq κ s)
      (curvatureCosine_sq_add_mul_curvatureSine_sq κ t) (cos_sq_add_sin_sq α) (cos_sq_add_sin_sq β)
    have key (a b d : ℝ) : 4 * ((1 - a) / 2 / κ * ((1 - b) / 2 / κ) *
        ((1 - κ * ((1 - a) / 2 / κ)) * (1 - κ * ((1 - b) / 2 / κ)))) -
        ((1 - d) / 2 / κ - (1 - a) / 2 / κ - (1 - b) / 2 / κ +
          2 * κ * ((1 - a) / 2 / κ * ((1 - b) / 2 / κ))) ^ 2 =
        ((1 - a ^ 2) * (1 - b ^ 2) - (a * b - d) ^ 2) / (4 * κ ^ 2) := by
      field_simp
      ring
    rw [key, this]
    field_simp

/-- The triangle inequality for angles with sum at most `π`. -/
private theorem sideDist_add_le (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (ht : 0 ≤ t) (ht' : √κ * t ≤ π) (α β : ℝ) :
    sideDist κ r t (α + β) ≤ sideDist κ r s α + sideDist κ s t β := by
  obtain ⟨W, hW⟩ := gram_identity hr hr' hs hs' ht ht' α β
  have hd := sqrt_mul_sideDist_le κ r t (α + β)
  have ha := sqrt_mul_sideDist_le κ r s α
  have hb := sqrt_mul_sideDist_le κ s t β
  have ha0 := sideDist_nonneg κ r s α
  have hb0 := sideDist_nonneg κ s t β
  have hd0 := sideDist_nonneg κ r t (α + β)
  generalize sideDist κ r s α = a at *
  generalize sideDist κ s t β = b at *
  generalize sideDist κ r t (α + β) = d at *
  have h0 := sqrt_nonneg κ
  rcases le_total π (√κ * (a + b)) with h | h
  · have h0' : 0 < √κ := by
      by_contra h1
      rw [le_antisymm (not_lt.1 h1) h0, zero_mul] at h
      exact pi_pos.not_ge h
    exact le_of_mul_le_mul_left (hd.trans h) h0'
  rw [← hav_le_hav_iff hd0 (add_nonneg ha0 hb0) hd h]
  have hc {x : ℝ} (hx : 0 ≤ x) (hx' : √κ * x ≤ π) :
      0 ≤ curvatureSine κ (x / 2) ∧ 0 ≤ curvatureCosine κ (x / 2) := by
    refine ⟨sn_nonneg (by positivity) (by nlinarith [pi_pos]), ?_⟩
    rcases lt_or_ge 0 κ with hκ | hκ
    · rw [curvatureCosine_of_pos hκ]
      exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, mul_nonneg h0 hx], by linarith⟩
    · exact (cs_pos (by positivity) (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity)).le
  obtain ⟨p0, p1⟩ := hc ha0 ha
  obtain ⟨q0, q1⟩ := hc hb0 hb
  have hp := curvatureCosine_sq_add_mul_curvatureSine_sq κ (a / 2)
  have hq := curvatureCosine_sq_add_mul_curvatureSine_sq κ (b / 2)
  have e : hav κ (a + b) = hav κ a + hav κ b - 2 * κ * (hav κ a * hav κ b) +
      2 * (curvatureSine κ (a / 2) * curvatureSine κ (b / 2) *
        (curvatureCosine κ (a / 2) * curvatureCosine κ (b / 2))) := by
    simp only [hav]
    rw [add_div, sn_add]
    linear_combination curvatureSine κ (b / 2) ^ 2 * hp + curvatureSine κ (a / 2) ^ 2 * hq
  have h1 : hav κ d - hav κ a - hav κ b + 2 * κ * (hav κ a * hav κ b) ≤
      2 * (curvatureSine κ (a / 2) * curvatureSine κ (b / 2) *
        (curvatureCosine κ (a / 2) * curvatureCosine κ (b / 2))) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (2 * (curvatureSine κ (a / 2) * curvatureSine κ (b / 2) *
        (curvatureCosine κ (a / 2) * curvatureCosine κ (b / 2)))) ^ 2 =
        4 * (hav κ a * hav κ b * ((1 - κ * hav κ a) * (1 - κ * hav κ b))) := by
      have hp' : 1 - κ * hav κ a = curvatureCosine κ (a / 2) ^ 2 := by rw [hav]; linarith
      have hq' : 1 - κ * hav κ b = curvatureCosine κ (b / 2) ^ 2 := by rw [hav]; linarith
      rw [hp', hq', hav, hav]
      ring
    rw [this]
    linarith [sq_nonneg W]
  linarith

/-- **The triangle inequality for cones.** If angles in `[0, π]` satisfy `γ ≤ α + β`, then the third
sides of the triangles with sides `(r, t)`, `(r, s)`, `(s, t)` and these angles satisfy the triangle
inequality. (For `κ = 0`: D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Proposition 3.6.13.) -/
theorem sideDist_triangle {γ : ℝ} (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (ht : 0 ≤ t) (ht' : √κ * t ≤ π) (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π) (hγ : γ ∈ Icc 0 π)
    (h : γ ≤ α + β) :
    sideDist κ r t γ ≤ sideDist κ r s α + sideDist κ s t β := by
  rcases le_total (α + β) π with h' | h'
  · exact (sideDist_le_sideDist hr hr' ht ht' hγ.1 h h').trans
      (sideDist_add_le hr hr' hs hs' ht ht' α β)
  · calc sideDist κ r t γ ≤ sideDist κ r t (π - β + β) :=
          sideDist_le_sideDist hr hr' ht ht' hγ.1 (by linarith [hγ.2]) (by linarith)
      _ ≤ sideDist κ r s (π - β) + sideDist κ s t β := sideDist_add_le hr hr' hs hs' ht ht' _ _
      _ ≤ _ := by
          gcongr
          exact sideDist_le_sideDist hr hr' hs hs' (by linarith [hβ.2]) (by linarith) hα.2

/-- **Broken lines.** The length of a broken line with vertices at the distances `ρ 0, …, ρ n` from
the origin and angles `θ 0, …, θ (n - 1)` between them is at least the third side for the angle
`min (∑ θ i) π`. -/
theorem sideDist_le_sum (ρ θ : ℕ → ℝ) (hρ : ∀ i, 0 ≤ ρ i ∧ √κ * ρ i ≤ π)
    (hθ : ∀ i, θ i ∈ Icc 0 π) (n : ℕ) :
    sideDist κ (ρ 0) (ρ n) (min (∑ i ∈ Finset.range n, θ i) π) ≤
      ∑ i ∈ Finset.range n, sideDist κ (ρ i) (ρ (i + 1)) (θ i) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero, min_eq_left pi_pos.le,
      sideDist_of_mul_eq_zero (hρ 0).1 (hρ 0).2 (hρ 0).1 (hρ 0).2 (by simp)]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : 0 ≤ ∑ i ∈ Finset.range n, θ i := Finset.sum_nonneg fun i _ => (hθ i).1
    refine (sideDist_triangle (hρ 0).1 (hρ 0).2 (hρ n).1 (hρ n).2 (hρ _).1 (hρ _).2
      ⟨le_min h0 pi_pos.le, min_le_right _ _⟩ (hθ n)
      ⟨le_min (add_nonneg h0 (hθ n).1) pi_pos.le, min_le_right _ _⟩ ?_).trans
      (add_le_add_left ih _)
    rcases min_choice (∑ i ∈ Finset.range n, θ i) π with h | h <;> rw [h]
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (le_add_of_nonneg_right (hθ n).1)

/-! ### Comparison angles -/

private theorem one_sub_two_mul_sin_half_sq (θ : ℝ) : 1 - 2 * sin (θ / 2) ^ 2 = cos θ := by
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ θ two_ne_zero]; ring

/-- **The comparison angle recovers the angle** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Example 10.2.2). -/
theorem compAngle_sideDist (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (hθ : θ ∈ Icc 0 π) : compAngle κ r s (sideDist κ r s θ) = θ := by
  have h0 := mul_pos (sn_pos hr hr') (sn_pos hs hs')
  have h1 := compHav_mul (c := sideDist κ r s θ) (sn_pos hr hr').ne' (sn_pos hs hs').ne'
  rw [hav_sideDist hr.le hr'.le hs.le hs'.le, add_sub_cancel_left, mul_comm] at h1
  rw [compAngle, mul_left_cancel₀ h0.ne' h1, one_sub_two_mul_sin_half_sq, arccos_cos hθ.1 hθ.2]

/-- The third side for the comparison angle is the given side. -/
theorem sideDist_compAngle {d : ℝ} (h : IsModelTriangle κ r s d) (hr : 0 < r) (hs : 0 < s) :
    sideDist κ r s (compAngle κ r s d) = d := by
  rw [sideDist_eq_iff_hav hr.le h.lt₁.le hs.le h.lt₂.le h.nonneg₃ h.lt₃.le]
  have h1 := compHav_mul (c := d) (h.sn_pos₁ hr).ne' (h.sn_pos₂ hs).ne'
  have h2 := h.cos_compAngle
  rw [← one_sub_two_mul_sin_half_sq] at h2
  rw [show sin (compAngle κ r s d / 2) ^ 2 = compHav κ r s d by linarith, mul_comm, h1]
  ring

/-- For given sides different from `0` and `π / √κ` the third side determines the angle. -/
theorem sideDist_inj (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π) :
    sideDist κ r s α = sideDist κ r s β ↔ α = β :=
  ⟨fun h => by rw [← compAngle_sideDist hr hr' hs hs' hα, h, compAngle_sideDist hr hr' hs hs' hβ],
    fun h => by rw [h]⟩

theorem sideDist_lt_sideDist (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (h0 : 0 ≤ α) (h : α < β) (hπ : β ≤ π) : sideDist κ r s α < sideDist κ r s β :=
  (sideDist_le_sideDist hr.le hr'.le hs.le hs'.le h0 h.le hπ).lt_of_ne fun h' =>
    h.ne ((sideDist_inj hr hr' hs hs' ⟨h0, h.le.trans hπ⟩ ⟨h0.trans h.le, hπ⟩).1 h')

/-! ### Symmetries -/

/-- The exchange of the poles of the sphere of curvature `κ > 0`. -/
theorem sideDist_reflect (hκ : 0 < κ) (r s θ : ℝ) :
    sideDist κ (π / √κ - r) (π / √κ - s) θ = sideDist κ r s θ := by
  have h (x : ℝ) : curvatureSine κ (π / √κ - x) = curvatureSine κ x := by
    have := (sqrt_pos.2 hκ).ne'
    rw [curvatureSine_of_pos hκ, curvatureSine_of_pos hκ, mul_sub, mul_div_cancel₀ _ this,
      sin_pi_sub]
  rw [sideDist, sideDist, h, h, sub_sub_sub_cancel_left, hav_sub_comm]

/-- For the angle `π` and sides with sum at least `π / √κ` the shortest path between the end points
goes through the other pole. -/
theorem sideDist_pi_of_pi_le (hκ : 0 < κ) (hr' : √κ * r ≤ π) (hs' : √κ * s ≤ π)
    (h : π ≤ √κ * (r + s)) : sideDist κ r s π = 2 * (π / √κ) - (r + s) := by
  have h0 := sqrt_pos.2 hκ
  have h1 {x : ℝ} (hx : √κ * x ≤ π) : x ≤ π / √κ := (le_div_iff₀' h0).2 hx
  have h2 : √κ * (π / √κ) = π := mul_div_cancel₀ _ h0.ne'
  rcases le_or_gt 0 r with hr | hr
  swap; · nlinarith
  rcases le_or_gt 0 s with hs | hs
  swap; · nlinarith
  rw [← sideDist_reflect hκ, sideDist_pi (by linarith [h1 hr']) (by rw [mul_sub, h2]; nlinarith)
    (by linarith [h1 hs']) (by rw [mul_sub, h2]; nlinarith) (by nlinarith)]
  ring

theorem havInv_div_sq_mul {c : ℝ} (hc : 0 < c) (u : ℝ) :
    havInv (κ / c ^ 2) (c ^ 2 * u) = c * havInv κ u := by
  have h1 : √(c ^ 2 * u) = c * √u := by rw [sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
  have h2 (k : ℝ) : √(k / c ^ 2) = √k / c := by rw [sqrt_div' k (sq_nonneg c), sqrt_sq hc.le]
  have h3 : -(κ / c ^ 2) = -κ / c ^ 2 := by ring
  have h4 (k : ℝ) : √k / c * (c * √u) = √k * √u := by field_simp
  have h5 : 0 < κ / c ^ 2 ↔ 0 < κ := by
    rw [div_pos_iff_of_pos_right (by positivity)]
  have h6 : κ / c ^ 2 = 0 ↔ κ = 0 := by
    rw [div_eq_zero_iff, or_iff_left (by positivity)]
  simp only [havInv, h1, h3, h2, h4, h5, h6]
  split_ifs <;> field_simp

/-- Scaling: lengths are multiplied by `c > 0`, the curvature is divided by `c²`. -/
theorem sideDist_div_sq_mul {c : ℝ} (hc : 0 < c) (κ r s θ : ℝ) :
    sideDist (κ / c ^ 2) (c * r) (c * s) θ = c * sideDist κ r s θ := by
  rw [sideDist, sideDist, ← havInv_div_sq_mul hc, ← mul_sub, hav_div_sq_mul,
    curvatureSine_div_sq_mul, curvatureSine_div_sq_mul]
  congr 1
  ring

end TopComb.MetricCones
