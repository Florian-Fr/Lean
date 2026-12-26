module

public import TopComb.LengthSpaces.UpperBounds
public import TopComb.MetricCones.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Sturm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small triangles in planes of different curvature

`sideDist κ a b θ` is the third side of a triangle in the plane of curvature `κ` with the sides `a`,
`b` and the angle `θ` between them. If `a` and `b` are at most `ρ`, the third sides for the
curvatures `κ` and `0` differ at most by the factor `curvatureSine κ ρ / ρ`, which tends to `1` as
`ρ → 0`.

* `sideDist_zero_mul_le`, `mul_sideDist_le`: the two estimates for `0 ≤ κ`.
* `sideDist_le_mul_of_nonpos`: the estimate for `κ ≤ 0`.
* `sideDist_le_add_mul_sub`: how the third side depends on the angle.
* `tendsto_sn_div`: the factor tends to `1`.
* `cs_mul_hav_cevianDist`, `IsCATOn.cs_mul_hav_dist_le`: the median of a triangle.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones
open scoped Topology

namespace TopComb.TangentCones

variable {κ ρ a b θ θ' t : ℝ}

theorem sn_le_self (hκ : 0 ≤ κ) (ht : 0 ≤ t) (h : √κ * t ≤ π) : curvatureSine κ t ≤ t := by
  simpa using curvatureSine_le_curvatureSine_of_ge hκ ht fun h0 => (sqrt_mul_le_iff h0).1 h

theorem self_le_sn_of_nonpos (hκ : κ ≤ 0) (ht : 0 ≤ t) : t ≤ curvatureSine κ t := by
  simpa using curvatureSine_le_curvatureSine_of_ge hκ ht fun h0 => absurd h0 (lt_irrefl _)

private theorem le_of_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y :=
  (le_abs_self x).trans (abs_le_of_sq_le_sq h hy)

theorem sn_div_mul_le (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρ' : √κ * ρ < π) (ht : t ∈ Icc 0 ρ) :
    curvatureSine κ ρ / ρ * t ≤ curvatureSine κ t := by
  have h := sn_mul_sn_le hκ ht.1 ht.2 hρ'
  rw [curvatureSine_zero_left, curvatureSine_zero_left] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
  linarith

theorem sn_div_pos (hρ : 0 < ρ) (hρ' : √κ * ρ < π) : 0 < curvatureSine κ ρ / ρ :=
  div_pos (sn_pos hρ hρ') hρ

theorem sn_div_le_one (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρ' : √κ * ρ < π) : curvatureSine κ ρ / ρ ≤ 1 :=
  (div_le_one hρ).2 (sn_le_self hκ hρ.le hρ'.le)

/-- The factor `curvatureSine κ ρ / ρ` tends to `1` as `ρ → 0`. -/
theorem tendsto_sn_div (κ : ℝ) : Tendsto (fun ρ => curvatureSine κ ρ / ρ) (𝓝[>] 0) (𝓝 1) :=
  (tendsto_curvatureSine_div_zero κ).mono_left (nhdsWithin_mono _ fun _ h => ne_of_gt h)

private theorem hav_sideDist_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) :
    (sideDist 0 a b θ / 2) ^ 2 = ((a - b) / 2) ^ 2 + a * b * sin (θ / 2) ^ 2 := by
  have h := hav_sideDist (κ := 0) (r := a) (s := b) ha (by simp [pi_pos.le]) hb
    (by simp [pi_pos.le]) θ
  simp only [hav_zero_left, curvatureSine_zero_left] at h
  linarith

private theorem abs_sub_half_mem (ha : a ∈ Icc 0 ρ) (hb : b ∈ Icc 0 ρ) : |a - b| / 2 ∈ Icc 0 ρ := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  refine ⟨by positivity, ?_⟩
  have : |a - b| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

private theorem sideDist_half_mem (ha : a ∈ Icc 0 ρ) (hb : b ∈ Icc 0 ρ) (hρ' : √κ * ρ ≤ π) :
    sideDist κ a b θ / 2 ∈ Icc 0 ρ := by
  have h := sideDist_le_add (κ := κ) ha.1 ((mul_le_mul_of_nonneg_left ha.2 (sqrt_nonneg _)).trans
    hρ') hb.1 ((mul_le_mul_of_nonneg_left hb.2 (sqrt_nonneg _)).trans hρ') θ
  exact ⟨by linarith [sideDist_nonneg κ a b θ], by linarith [ha.2, hb.2]⟩

private theorem hav_sideDist_sn (ha : a ∈ Icc 0 ρ) (hb : b ∈ Icc 0 ρ) (hρ' : √κ * ρ ≤ π) :
    curvatureSine κ (sideDist κ a b θ / 2) ^ 2 =
      curvatureSine κ (|a - b| / 2) ^ 2 +
        curvatureSine κ a * curvatureSine κ b * sin (θ / 2) ^ 2 := by
  have h := hav_sideDist (κ := κ) ha.1 ((mul_le_mul_of_nonneg_left ha.2 (sqrt_nonneg _)).trans hρ')
    hb.1 ((mul_le_mul_of_nonneg_left hb.2 (sqrt_nonneg _)).trans hρ') θ
  rwa [← hav_abs κ (a - b)] at h

section Nonneg

variable (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρ' : √κ * ρ < π) (ha : a ∈ Icc 0 ρ) (hb : b ∈ Icc 0 ρ)
include hκ hρ hρ' ha hb

/-- For `0 ≤ κ` the third side in the Euclidean plane is at most `ρ / curvatureSine κ ρ` times the
third side in the plane of curvature `κ`. -/
theorem sideDist_zero_mul_le (θ : ℝ) :
    curvatureSine κ ρ / ρ * sideDist 0 a b θ ≤ sideDist κ a b θ := by
  have hq := sn_div_pos hρ hρ'
  set q := curvatureSine κ ρ / ρ with hqd
  have hs {t : ℝ} (ht : t ∈ Icc 0 ρ) : q * t ≤ curvatureSine κ t := sn_div_mul_le hκ hρ hρ' ht
  have h1 := hav_sideDist_sn (θ := θ) ha hb hρ'.le
  have h2 := hav_sideDist_zero ha.1 hb.1 θ
  have hm := abs_sub_half_mem ha hb
  have hd := sideDist_half_mem (θ := θ) ha hb hρ'.le
  have h3 := pow_le_pow_left₀ (mul_nonneg hq.le hm.1) (hs hm) 2
  have h4 := mul_le_mul (hs ha) (hs hb) (mul_nonneg hq.le hb.1)
    ((mul_nonneg hq.le ha.1).trans (hs ha))
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (sin (θ / 2)))
  have h6 : curvatureSine κ (sideDist κ a b θ / 2) ≤ sideDist κ a b θ / 2 :=
    sn_le_self hκ hd.1 ((mul_le_mul_of_nonneg_left hd.2 (sqrt_nonneg _)).trans hρ'.le)
  have h7 : 0 ≤ curvatureSine κ (sideDist κ a b θ / 2) := (mul_nonneg hq.le hd.1).trans (hs hd)
  have h8 := pow_le_pow_left₀ h7 h6 2
  have h9 : (q * (sideDist 0 a b θ / 2)) ^ 2 ≤ (sideDist κ a b θ / 2) ^ 2 := by
    rw [mul_pow, h2]
    have : (|a - b| / 2) ^ 2 = ((a - b) / 2) ^ 2 := by rw [div_pow, sq_abs, div_pow]
    rw [mul_pow, this] at h3
    linarith
  have h10 := le_of_sq h9 hd.1
  linarith

/-- For `0 ≤ κ` the third side in the plane of curvature `κ` is at most `ρ / curvatureSine κ ρ`
times the third side in the Euclidean plane. -/
theorem mul_sideDist_le (θ : ℝ) :
    curvatureSine κ ρ / ρ * sideDist κ a b θ ≤ sideDist 0 a b θ := by
  have hq := sn_div_pos hρ hρ'
  set q := curvatureSine κ ρ / ρ with hqd
  have hs {t : ℝ} (ht : t ∈ Icc 0 ρ) : q * t ≤ curvatureSine κ t := sn_div_mul_le hκ hρ hρ' ht
  have hu {t : ℝ} (ht : t ∈ Icc 0 ρ) : curvatureSine κ t ≤ t :=
    sn_le_self hκ ht.1 ((mul_le_mul_of_nonneg_left ht.2 (sqrt_nonneg _)).trans hρ'.le)
  have hp {t : ℝ} (ht : t ∈ Icc 0 ρ) : 0 ≤ curvatureSine κ t :=
    (mul_nonneg hq.le ht.1).trans (hs ht)
  have h1 := hav_sideDist_sn (θ := θ) ha hb hρ'.le
  have h2 := hav_sideDist_zero ha.1 hb.1 θ
  have hm := abs_sub_half_mem ha hb
  have hd := sideDist_half_mem (θ := θ) ha hb hρ'.le
  have h3 := pow_le_pow_left₀ (hp hm) (hu hm) 2
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul (hu ha) (hu hb) (hp hb) ha.1)
    (sq_nonneg (sin (θ / 2)))
  have h8 := pow_le_pow_left₀ (mul_nonneg hq.le hd.1) (hs hd) 2
  have h9 : (q * (sideDist κ a b θ / 2)) ^ 2 ≤ (sideDist 0 a b θ / 2) ^ 2 := by
    rw [h2]
    have : (|a - b| / 2) ^ 2 = ((a - b) / 2) ^ 2 := by rw [div_pow, sq_abs, div_pow]
    rw [this] at h3
    linarith
  have h10 := le_of_sq h9 (by linarith [sideDist_nonneg 0 a b θ])
  linarith

end Nonneg

/-- For `κ ≤ 0` the third side in the plane of curvature `κ` is at most `curvatureSine κ ρ / ρ`
times the third side in the Euclidean plane. -/
theorem sideDist_le_mul_of_nonpos (hκ : κ ≤ 0) (hρ : 0 < ρ) (ha : a ∈ Icc 0 ρ) (hb : b ∈ Icc 0 ρ)
    (θ : ℝ) : sideDist κ a b θ ≤ curvatureSine κ ρ / ρ * sideDist 0 a b θ := by
  have hκ0 : √κ = 0 := sqrt_eq_zero_of_nonpos hκ
  have hρ' : √κ * ρ < π := by simp [hκ0, pi_pos]
  have hq := sn_div_pos hρ hρ'
  have hs {t : ℝ} (ht : t ∈ Icc 0 ρ) : curvatureSine κ t ≤ curvatureSine κ ρ / ρ * t := by
    have h := sn_mul_sn_le hκ ht.1 ht.2 (by simp [pi_pos])
    rw [curvatureSine_zero_left, curvatureSine_zero_left] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    linarith
  set q := curvatureSine κ ρ / ρ with hqd
  have hu {t : ℝ} (ht : 0 ≤ t) : t ≤ curvatureSine κ t := self_le_sn_of_nonpos hκ ht
  have h1 := hav_sideDist_sn (θ := θ) ha hb hρ'.le
  have h2 := hav_sideDist_zero ha.1 hb.1 θ
  have hm := abs_sub_half_mem ha hb
  have hd := sideDist_half_mem (θ := θ) ha hb hρ'.le
  have h3 := pow_le_pow_left₀ (hm.1.trans (hu hm.1)) (hs hm) 2
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul (hs ha) (hs hb) (hb.1.trans (hu hb.1))
    (mul_nonneg hq.le ha.1)) (sq_nonneg (sin (θ / 2)))
  have h8 := pow_le_pow_left₀ hd.1 (hu hd.1) 2
  have h9 : (sideDist κ a b θ / 2) ^ 2 ≤ (q * (sideDist 0 a b θ / 2)) ^ 2 := by
    rw [mul_pow, h2]
    have : (|a - b| / 2) ^ 2 = ((a - b) / 2) ^ 2 := by rw [div_pow, sq_abs, div_pow]
    rw [mul_pow, this] at h3
    linarith
  have h10 := le_of_sq h9 (mul_nonneg hq.le (by linarith [sideDist_nonneg 0 a b θ]))
  linarith

/-- If the angle grows from `θ` to `θ'`, the third side of a Euclidean triangle grows at most by
`b * (θ' - θ)`. -/
theorem sideDist_le_add_mul_sub (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : θ ∈ Icc 0 π) (hθ' : θ' ∈ Icc 0 π)
    (h : θ ≤ θ') : sideDist 0 a b θ' ≤ sideDist 0 a b θ + b * (θ' - θ) := by
  have h0 {t : ℝ} : √0 * t ≤ π := by simp [pi_pos.le]
  have h1 := sideDist_triangle (κ := 0) (r := a) (s := b) (t := b) ha h0 hb h0 hb h0 hθ
    (β := θ' - θ) ⟨by linarith, by linarith [hθ.1, hθ'.2]⟩ hθ' (by linarith)
  refine h1.trans (add_le_add_right ?_ _)
  refine le_of_sq ?_ (mul_nonneg hb (by linarith))
  rw [sideDist_zero_curvature_sq hb hb]
  nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 (Real.one_sub_sq_div_two_le_cos (x := θ' - θ)))]

/-! ### Midpoints -/

/-- **The median of a triangle** with the sides `a`, `b`, `2 * c` in the plane of curvature `κ`. -/
theorem cs_mul_hav_cevianDist (h : IsModelTriangle κ a (t + t) b) (ht : 0 ≤ t) :
    curvatureCosine κ t * hav κ (cevianDist κ a b t t) = (hav κ a + hav κ b) / 2 - hav κ t := by
  rcases ht.eq_or_lt with rfl | h0
  · have h1 := h.cevianDist_zero_left_part
    have h2 : a = b := le_antisymm (by simpa using h.le₁) (by simpa using h.le₃)
    rw [h1, ← h2]
    simp
  have hs := sn_pos h0 (h.lt_left ht)
  have h1 := h.stewart ht ht
  rw [sn_add] at h1
  have h2 : hav κ t = curvatureSine κ (t / 2) * curvatureSine κ (t / 2) := by rw [hav, sq]
  rw [h2]
  rw [show (t + t) / 2 = t by ring] at h1
  refine mul_left_cancel₀ (mul_pos two_pos hs).ne' ?_
  linear_combination h1

variable {X : Type*} [PseudoMetricSpace X] {U : Set X} {x y z m : X}

/-- The comparison for the distance from a midpoint, for curvature at most `κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.cs_mul_hav_dist_le (h : IsCATOn κ U) (hx : x ∈ U)
    (hy : y ∈ U) (hz : z ∈ U) (h1 : dist x m = dist x y / 2) (h2 : dist m y = dist x y / 2)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) (hd : √κ * dist z m ≤ π)
    (hc : √κ * dist x y ≤ π) :
    curvatureCosine κ (dist x y / 2) * hav κ (dist z m) ≤
      (hav κ (dist z x) + hav κ (dist z y)) / 2 - hav κ (dist x y / 2) := by
  have h3 : dist x m + dist m y = dist x y := by linarith
  have h4 := h.dist_le hx hy hz h3 hp
  have h5 := isModelTriangle_dist_add h3 hp
  rw [h1, h2] at h4 h5
  rw [← cs_mul_hav_cevianDist h5 (by positivity)]
  exact mul_le_mul_of_nonneg_left ((le_cevianDist_iff_hav dist_nonneg hd).1 h4)
    (cs_nonneg (by positivity) (by linarith))

end TopComb.TangentCones
