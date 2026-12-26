module

public import TopComb.Strainers.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Distances from a point and comparison angles, to first order

Let `a` and `p` be two points of a metric space, with `dist p a < π / √κ` if `κ > 0`. For points
`x`, `y` near `p` the distance from `a` changes from `x` to `y` by about `- dist x y * cos θ`, where
`θ` is the comparison angle at `x` for `y` and `a` in the plane of curvature `κ`: the error is at
most `η * dist x y` for every given `η > 0`, if `x` and `y` are close enough to `p`
(`eventually_abs_dist_sub_le`). This is the law of cosines to first order, and it holds in every
metric space and for all `κ`. It follows that the comparison angles at `x` and at `y` have a sum
close to `π` (`eventually_abs_pointAngle_add_sub_pi_lt`), as in a triangle with one short side.

The statements have the form "for all small `r > 0` and all points of the ball of radius `r`", so
that finitely many of them can be combined.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.Strainers

/-! ### The law of cosines -/

section Real

variable {κ d₀ η : ℝ}

theorem hasStrictDerivAt_hav (κ t : ℝ) :
    HasStrictDerivAt (hav κ) (curvatureSine κ t / 2) t := by
  have h1 : HasDerivAt (hav κ) (curvatureSine κ t / 2) t := by
    have h2 := ((hasDerivAt_curvatureSine κ (t / 2)).comp t
      ((hasDerivAt_id t).div_const 2)).pow 2
    refine h2.congr_deriv ?_
    have h3 := sn_add κ (t / 2) (t / 2)
    rw [add_halves] at h3
    simp only [Function.comp_apply, id]
    rw [h3]
    push_cast
    ring
  have h4 : ContDiff ℝ 1 (hav κ) :=
    (((contDiff_curvatureSine κ).of_le (by exact_mod_cast le_top)).comp
      (contDiff_id.div_const 2)).pow 2
  exact h4.contDiffAt.hasStrictDerivAt h1 one_ne_zero

/-- **The law of cosines to first order**: for a triangle in the plane of curvature `κ` with a short
side `s`, a side `d` close to `d₀` and the third side `e`, the difference `e - d` is close to
`- s cos θ`, where `θ` is the angle between the sides `s` and `d`. -/
theorem eventually_abs_sub_add_mul_cos_le (h0 : 0 < d₀) (hd₀ : √κ * d₀ < π) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d s e : ℝ, |d - d₀| < r → 0 < s → s < r → |e - d| ≤ s →
      |e - d + s * cos (compAngle κ s d e)| ≤ η * s := by
  set D := curvatureSine κ d₀ / 2 with hD
  have hsn : 0 < curvatureSine κ d₀ := sn_pos h0 hd₀
  have hD0 : 0 < D := by positivity
  -- three estimates near `d₀` and near `0`
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (d₀, d₀),
      |hav κ q.1 - hav κ q.2 - D * (q.1 - q.2)| ≤ η * D / 4 * |q.1 - q.2| := by
    have := (hasStrictDerivAt_hav κ d₀).isLittleO.def (c := η * D / 4) (by positivity)
    filter_upwards [this] with q hq
    simpa [mul_comm] using hq
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |curvatureSine κ s - s| ≤ η * D / (4 * (2 * D + 1)) * |s| := by
    have h3 : HasDerivAt (curvatureSine κ) 1 0 := by
      simpa using hasDerivAt_curvatureSine κ 0
    have := (hasDerivAt_iff_isLittleO.1 h3).def (c := η * D / (4 * (2 * D + 1))) (by positivity)
    filter_upwards [this] with s hs
    simpa using hs
  have h3 : ∀ᶠ d in 𝓝 d₀, |curvatureSine κ d - 2 * D| < min 1 (η * D / 4) := by
    have hc : Tendsto (fun d => |curvatureSine κ d - 2 * D|) (𝓝 d₀) (𝓝 0) := by
      have : Continuous fun d => |curvatureSine κ d - 2 * D| :=
        ((contDiff_curvatureSine κ).continuous.sub continuous_const).abs
      convert this.tendsto d₀ using 2
      rw [hD, mul_div_cancel₀ _ two_ne_zero, sub_self, abs_zero]
    exact hc.eventually_lt_const (by positivity)
  have h4 : ∀ᶠ r in 𝓝 (0 : ℝ), √κ * (2 * d₀ + 6 * r) < 2 * π := by
    have hc : Continuous fun r : ℝ => √κ * (2 * d₀ + 6 * r) := by fun_prop
    exact (hc.tendsto 0).eventually_lt_const (by linarith)
  obtain ⟨r₁, hr₁, H1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨r₂, hr₂, H2⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨r₃, hr₃, H3⟩ := Metric.eventually_nhds_iff.1 h3
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr₁), Ioo_mem_nhdsGT hr₂, Ioo_mem_nhdsGT hr₃,
    Ioo_mem_nhdsGT (half_pos h0), h4.filter_mono nhdsWithin_le_nhds] with r hra hrb hrc hrd hre
  intro d s e hd hs hsr he
  have hd' := abs_lt.1 hd
  have he' := abs_le.1 he
  have hT : IsModelTriangle κ s d e := by
    refine ⟨by linarith [hrd.2], by linarith, by linarith, lt_of_le_of_lt ?_ hre⟩
    exact mul_le_mul_of_nonneg_left (by linarith [hrd.2]) (sqrt_nonneg κ)
  have hd0 : 0 < d := by linarith [hrd.2]
  have k1 := H1 (y := (e, d - s)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [hra.2])
  have k2 := H2 (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsr.trans hrb.2)
  have k3 := H3 (y := d) (by rw [Real.dist_eq]; exact hd.trans hrc.2)
  simp only at k1
  rw [abs_of_pos hs] at k2
  have k4 := compHav_mul (c := e) (hT.sn_pos₁ hs).ne' (hT.sn_pos₂ hd0).ne'
  rw [hav_sub_comm] at k4
  have k5 := hT.compHav_nonneg
  have k6 := hT.compHav_le_one
  rw [hT.cos_compAngle]
  set c := compHav κ s d e
  -- the product `sn s * sn d` is close to `2 D s`
  have k7 : |curvatureSine κ s * curvatureSine κ d - 2 * D * s| ≤ η * D / 2 * s := by
    have m1 : |curvatureSine κ d| ≤ 2 * D + 1 := by
      have := abs_lt.1 (k3.trans_le (min_le_left _ _))
      rw [abs_le]; constructor <;> linarith
    have m2 : |curvatureSine κ d - 2 * D| ≤ η * D / 4 := (k3.trans_le (min_le_right _ _)).le
    calc |curvatureSine κ s * curvatureSine κ d - 2 * D * s|
        = |(curvatureSine κ s - s) * curvatureSine κ d + s * (curvatureSine κ d - 2 * D)| := by
          congr 1; ring
      _ ≤ |curvatureSine κ s - s| * |curvatureSine κ d| + s * |curvatureSine κ d - 2 * D| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hs]
      _ ≤ η * D / (4 * (2 * D + 1)) * s * (2 * D + 1) + s * (η * D / 4) := by gcongr
      _ = η * D / 2 * s := by field_simp; ring
  have k8 : |e - (d - s)| ≤ 2 * s := by rw [abs_le]; constructor <;> linarith
  have k9 : |D * (e - d + s * (1 - 2 * c))| ≤ η * D * s := by
    have e1 : D * (e - d + s * (1 - 2 * c)) =
        c * (curvatureSine κ s * curvatureSine κ d - 2 * D * s) -
          (hav κ e - hav κ (d - s) - D * (e - (d - s))) := by
      linear_combination -k4
    rw [e1]
    calc |c * (curvatureSine κ s * curvatureSine κ d - 2 * D * s) -
          (hav κ e - hav κ (d - s) - D * (e - (d - s)))|
        ≤ |c| * |curvatureSine κ s * curvatureSine κ d - 2 * D * s| +
          |hav κ e - hav κ (d - s) - D * (e - (d - s))| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul]
      _ ≤ 1 * (η * D / 2 * s) + η * D / 4 * (2 * s) := by
          gcongr
          · rw [abs_of_nonneg k5]; exact k6
          · exact k1.trans (by gcongr)
      _ = η * D * s := by ring
  rw [abs_mul, abs_of_pos hD0] at k9
  exact le_of_mul_le_mul_left (by linarith) hD0

/-- If the cosines of two angles in `[0, π]` are almost opposite, then the sum of the angles is
close to `π`. -/
theorem abs_add_sub_pi_le {α β : ℝ} (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π)
    (h : |cos α + cos β| ≤ 2 * η ^ 2) (hη : 0 ≤ η) : |α + β - π| ≤ π * η := by
  wlog hle : π ≤ α + β generalizing α β
  · have := this (α := π - α) (β := π - β) ⟨by linarith [hα.2], by linarith [hα.1]⟩
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩ (by
        rw [cos_pi_sub, cos_pi_sub, ← abs_neg]; convert h using 2; ring) (by linarith)
    rw [← abs_neg]; convert this using 2; ring
  have ht0 : 0 ≤ α + β - π := by linarith
  have ht1 : α + β - π ≤ π := by linarith [hα.2, hβ.2]
  -- `1 - cos t` is at most the difference of the cosines
  have h1 : 1 - cos (α + β - π) ≤ |cos α + cos β| := by
    have h2 : cos α + cos β = -(2 * sin ((α + β - π) / 2) * cos ((α - β) / 2)) := by
      rw [cos_add_cos, show (α + β - π) / 2 = (α + β) / 2 - π / 2 by ring, sin_sub_pi_div_two]
      ring
    have h3 : 1 - cos (α + β - π) = 2 * sin ((α + β - π) / 2) * sin ((α + β - π) / 2) := by
      have := cos_two_mul ((α + β - π) / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [sin_sq_add_cos_sq ((α + β - π) / 2)]
    have h4 : 0 ≤ sin ((α + β - π) / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h5 : sin ((α + β - π) / 2) ≤ cos ((α - β) / 2) := by
      rw [← cos_pi_div_two_sub, ← cos_abs ((α - β) / 2)]
      refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_le]
      constructor <;> linarith [hα.2, hβ.2]
    rw [h2, h3, abs_neg]
    refine le_trans ?_ (le_abs_self _)
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have h7 : cos (α + β - π) ≤ 1 - 2 / π ^ 2 * (α + β - π) ^ 2 := by
    have h9 := mul_le_sin (x := (α + β - π) / 2) (by linarith) (by linarith)
    have h10 := pow_le_pow_left₀ (by positivity) h9 2
    have h11 := cos_two_mul ((α + β - π) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h11
    have h12 : (2 / π * ((α + β - π) / 2)) ^ 2 = 1 / π ^ 2 * (α + β - π) ^ 2 := by ring
    rw [h12] at h10
    have h13 : 2 / π ^ 2 * (α + β - π) ^ 2 = 2 * (1 / π ^ 2 * (α + β - π) ^ 2) := by ring
    linarith [sin_sq_add_cos_sq ((α + β - π) / 2)]
  have h8 : (α + β - π) ^ 2 ≤ (π * η) ^ 2 := by
    have h9 : 2 / π ^ 2 * (α + β - π) ^ 2 ≤ 2 * η ^ 2 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h9
    nlinarith
  exact abs_le_of_sq_le_sq h8 (by positivity)

end Real

/-! ### Points near a given point -/

theorem tendsto_two_mul_nhdsGT_zero : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun r : ℝ => 2 * r := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos two_pos hr

section Metric

variable {X : Type*} [MetricSpace X] {κ η : ℝ} {p a : X}

/-- **First variation of the distance in terms of comparison angles.** For points `x`, `y` near `p`
the difference `dist y a - dist x a` is `- dist x y * cos θ` up to `η * dist x y`, where `θ` is the
comparison angle at `x` for `y` and `a`. -/
theorem eventually_abs_dist_sub_le (h0 : 0 < dist p a) (hpa : √κ * dist p a < π) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, x ≠ y →
      |dist y a - dist x a + dist x y * cos (pointAngle κ x y a)| ≤ η * dist x y := by
  have h1 := eventually_abs_sub_add_mul_cos_le h0 hpa hη
  filter_upwards [tendsto_two_mul_nhdsGT_zero.eventually h1, self_mem_nhdsWithin]
    with r H (hr : 0 < r) x hx y hy hxy
  rw [Metric.mem_ball] at hx hy
  refine H _ _ _ ?_ (dist_pos.2 hxy) ?_ ?_
  · refine (abs_dist_sub_le _ _ _).trans_lt (by linarith)
  · linarith [dist_triangle_right x y p]
  · rw [dist_comm x y]; exact abs_dist_sub_le _ _ _

/-- **The comparison angles at the end points of a short side have sum close to `π`.** -/
theorem eventually_abs_pointAngle_add_sub_pi_lt (h0 : 0 < dist p a) (hpa : √κ * dist p a < π)
    (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, x ≠ y →
      |pointAngle κ x y a + pointAngle κ y x a - π| < η := by
  have hη' : 0 < η / (2 * π) := by positivity
  filter_upwards [eventually_abs_dist_sub_le h0 hpa (pow_pos hη' 2)] with r H x hx y hy hxy
  have h1 := abs_le.1 (H x hx y hy hxy)
  have h2 := abs_le.1 (H y hy x hx hxy.symm)
  rw [dist_comm y x] at h2
  have hd := dist_pos.2 hxy
  refine (abs_add_sub_pi_le (η := η / (2 * π)) ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩ ?_ hη'.le).trans_lt ?_
  · refine le_of_mul_le_mul_left ?_ hd
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, abs_le]
    constructor <;> nlinarith
  · rw [mul_div_assoc', mul_comm 2 π, mul_div_mul_left _ _ pi_ne_zero]
    linarith

end Metric

end TopComb.Strainers
