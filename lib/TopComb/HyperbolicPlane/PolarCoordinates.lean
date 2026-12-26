module

public import TopComb.HyperbolicPlane.DiscMotions
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Polar coordinates in the hyperbolic plane

The disc of curvature `-1` is `ScaledSpace 2 PoincareDisc`; its points are written as complex
numbers by `discCoe`. In the Euclidean polar coordinates `(r, ρ)`, `z = r e^{iρ}`, the metric has
the coefficients `E = 4 / (1 - r²)²`, `F = 0`, `G = 4 r² / (1 - r²)²`. In the coordinates `(d, ρ)`,
where `d` is the distance to the centre, the coefficients are `E = 1`, `F = 0`, `G = sinh² d`.

## Main definitions and results

* `sq_density_polar`: the coefficients in the coordinates `(r, ρ)`.
* `geodesicPolar d ρ`: the point with the polar coordinates `(d, ρ)`;
  `discCoe_geodesicPolar`, `dist_center_geodesicPolar`, `exists_geodesicPolar_eq`.
* `sq_density_geodesicPolar`: the coefficients in the coordinates `(d, ρ)`.
* `dist_center_eq_log`, `dist_center_eq_integral`:
  `d = ln ((1 + r) / (1 - r)) = ∫₀ʳ 2 / (1 - s²) ds`.
* `cosh_dist_geodesicPolar`: the distance in the coordinates `(d, ρ)`.
* `eVariationOn_geodesicPolar`: the length `∫ √(d'² + sinh² d ρ'²)`.
* `eVariationOn_circle`: the circle of radius `d` has the length `2 π sinh d`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Section 5.3.1,
  Exercise 5.3.5 and Lemma 5.3.6.
-/

@[expose] public section

open Set Filter Complex TauCeti MeasureTheory TopComb.MetricConvergence TopComb.LengthStructures
open scoped ComplexConjugate ENNReal ContDiff

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### Euclidean polar coordinates -/

/-- The derivative of a path in polar coordinates. -/
theorem hasDerivAt_polar {R ρ : ℝ → ℝ} {R' ρ' t : ℝ} (hR : HasDerivAt R R' t)
    (hρ : HasDerivAt ρ ρ' t) :
    HasDerivAt (fun s ↦ (R s : ℂ) * exp (ρ s * I)) ((R' + R t * ρ' * I) * exp (ρ t * I)) t := by
  have h := hR.ofReal_comp.mul ((hρ.ofReal_comp.mul_const I).cexp)
  refine h.congr_deriv ?_
  ring

theorem norm_sq_deriv_polar (R R' ρ ρ' : ℝ) :
    ‖(R' + R * ρ' * I) * exp (ρ * I)‖ ^ 2 = R' ^ 2 + R ^ 2 * ρ' ^ 2 := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- **The coefficients of the metric of the disc in polar coordinates.** For the map
`(r, ρ) ↦ r e^{iρ}` the vector `a ∂/∂r + b ∂/∂ρ` has at `(r, ρ)` the squared length
`4 / (1 - r²)² a² + 4 r² / (1 - r²)² b²`. -/
theorem sq_density_polar (r ρ a b : ℝ) :
    (2 / (1 - ‖(r : ℂ) * exp (ρ * I)‖ ^ 2) *
      ‖(a : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) * exp (ρ * I)) r +
        b * deriv (fun s : ℝ ↦ (r : ℂ) * exp (s * I)) ρ‖) ^ 2 =
      4 / (1 - r ^ 2) ^ 2 * a ^ 2 + 4 * r ^ 2 / (1 - r ^ 2) ^ 2 * b ^ 2 := by
  have h1 := (hasDerivAt_polar (hasDerivAt_id r) (hasDerivAt_const r ρ)).deriv
  have h2 := (hasDerivAt_polar (hasDerivAt_const ρ r) (hasDerivAt_id ρ)).deriv
  simp only [id] at h1 h2
  have h3 : (a : ℂ) * (((1 : ℝ) + r * (0 : ℝ) * I) * exp (ρ * I)) +
      b * (((0 : ℝ) + r * (1 : ℝ) * I) * exp (ρ * I)) =
      ((a : ℝ) + r * (b : ℝ) * I) * exp (ρ * I) := by
    push_cast
    ring
  rw [h1, h2, h3, mul_pow, norm_sq_deriv_polar, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_eq_abs, sq_abs, div_pow]
  ring

/-! ### Geodesic polar coordinates -/

/-- The point of the disc of curvature `-1` with the distance `d` to the centre in the direction
`e^{iρ}`. For `d < 0` this is the point in the opposite direction. -/
def geodesicPolar (d ρ : ℝ) : ScaledSpace 2 PoincareDisc :=
  toScaled 2 (PoincareDisc.radialGeodesic (Circle.exp ρ) (d / 2))

theorem discCoe_geodesicPolar (d ρ : ℝ) :
    discCoe (geodesicPolar d ρ) = (Real.tanh (d / 2) : ℝ) * exp (ρ * I) := by
  rw [mul_comm]
  exact PoincareDisc.coe_radialGeodesic _ _

/-- The rays from the centre are geodesics. -/
theorem isometry_geodesicPolar (ρ : ℝ) : Isometry fun d ↦ geodesicPolar d ρ := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [geodesicPolar, geodesicPolar, dist_toScaled, (PoincareDisc.isometry_radialGeodesic _).dist_eq,
    Real.dist_eq, Real.dist_eq, ← abs_mul]
  congr 1
  ring

theorem discCoe_geodesicPolar_zero (ρ : ℝ) : discCoe (geodesicPolar 0 ρ) = 0 := by
  simp [discCoe_geodesicPolar]

/-- The distance of the point with the polar coordinates `(d, ρ)` to the centre is `d`. -/
theorem dist_center_geodesicPolar {o : ScaledSpace 2 PoincareDisc} (ho : discCoe o = 0) {d : ℝ}
    (hd : 0 ≤ d) (ρ : ℝ) : dist o (geodesicPolar d ρ) = d := by
  have h1 : o = geodesicPolar 0 ρ :=
    discCoe_injective (ho.trans (discCoe_geodesicPolar_zero ρ).symm)
  rw [h1, (isometry_geodesicPolar ρ).dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hd]

/-- The distance to the centre is `2 artanh |z|`. -/
theorem dist_center_eq_artanh {o : ScaledSpace 2 PoincareDisc} (ho : discCoe o = 0)
    (z : ScaledSpace 2 PoincareDisc) : dist z o = 2 * Real.artanh ‖discCoe z‖ := by
  rw [dist_eq_two_mul_hyperbolicDist, ho, hyperbolicDist_zero_right]

/-- **The distance to the centre of the disc** is `ln ((1 + r) / (1 - r))`, where `r = |z|`. -/
theorem dist_center_eq_log {o : ScaledSpace 2 PoincareDisc} (ho : discCoe o = 0)
    (z : ScaledSpace 2 PoincareDisc) :
    dist z o = Real.log ((1 + ‖discCoe z‖) / (1 - ‖discCoe z‖)) := by
  have h1 := norm_discCoe_lt_one z
  rw [dist_center_eq_artanh ho, Real.artanh_eq_half_log ⟨by linarith [norm_nonneg (discCoe z)],
    h1.le⟩]
  ring

/-- The distance to the centre of the disc is `∫₀ʳ 2 / (1 - s²) ds`, where `r = |z|`. -/
theorem dist_center_eq_integral {o : ScaledSpace 2 PoincareDisc} (ho : discCoe o = 0)
    (z : ScaledSpace 2 PoincareDisc) :
    dist z o = ∫ s in (0 : ℝ)..‖discCoe z‖, 2 / (1 - s ^ 2) := by
  have h1 := norm_discCoe_lt_one z
  have h0 := norm_nonneg (discCoe z)
  have h2 (s : ℝ) (hs : s ∈ uIcc 0 ‖discCoe z‖) : 0 < 1 + s ∧ 0 < 1 - s := by
    rw [uIcc_of_le h0] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ Real.log (1 + s) - Real.log (1 - s)), dist_center_eq_log ho,
    Real.log_div (by linarith) (by linarith)]
  · simp
  · intro s hs
    obtain ⟨h3, h4⟩ := h2 s hs
    have h5 := (((hasDerivAt_id s).const_add 1).log h3.ne').sub
      (((hasDerivAt_id s).const_sub 1).log h4.ne')
    refine h5.congr_deriv ?_
    have h6 : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
    simp only [id]
    rw [h6]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun s hs ↦ ?_)
    obtain ⟨h3, h4⟩ := h2 s hs
    have h6 : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
    rw [h6]
    positivity

/-- Every point of the disc has polar coordinates `(d, ρ)`, where `d` is the distance to the
centre. -/
theorem exists_geodesicPolar_eq {o : ScaledSpace 2 PoincareDisc} (ho : discCoe o = 0)
    (z : ScaledSpace 2 PoincareDisc) : geodesicPolar (dist z o) (arg (discCoe z)) = z := by
  apply discCoe_injective
  have h1 := norm_discCoe_lt_one z
  rw [discCoe_geodesicPolar, dist_center_eq_artanh ho, mul_div_cancel_left₀ _ two_ne_zero,
    Real.tanh_artanh ⟨by linarith [norm_nonneg (discCoe z)], h1⟩, norm_mul_exp_arg_mul_I]

/-! ### Metric coefficients in geodesic polar coordinates -/

private theorem density_identity (d a b : ℝ) :
    (2 / (1 - Real.tanh (d / 2) ^ 2)) ^ 2 *
      ((1 / Real.cosh (d / 2) ^ 2 * (a / 2)) ^ 2 + Real.tanh (d / 2) ^ 2 * b ^ 2) =
      a ^ 2 + Real.sinh d ^ 2 * b ^ 2 := by
  have hc := (Real.cosh_pos (d / 2)).ne'
  have h1 : 1 - Real.tanh (d / 2) ^ 2 = 1 / Real.cosh (d / 2) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq_sub_sinh_sq (d / 2)]
  have h2 : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
    rw [← Real.sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [h1, h2, Real.tanh_eq_sinh_div_cosh]
  field_simp

private theorem hasDerivAt_discCoe_geodesicPolar {d ρ : ℝ → ℝ} {d' ρ' t : ℝ}
    (hd : HasDerivAt d d' t) (hρ : HasDerivAt ρ ρ' t) :
    HasDerivAt (fun s ↦ discCoe (geodesicPolar (d s) (ρ s)))
      (((1 / Real.cosh (d t / 2) ^ 2 * (d' / 2) : ℝ) + Real.tanh (d t / 2) * ρ' * I) *
        exp (ρ t * I)) t := by
  have h1 := (Real.hasDerivAt_tanh (d t / 2)).comp t (hd.div_const 2)
  exact (hasDerivAt_polar h1 hρ).congr_of_eventuallyEq
    (.of_forall fun s ↦ discCoe_geodesicPolar _ _)

private theorem norm_discCoe_geodesicPolar_sq (d ρ : ℝ) :
    ‖discCoe (geodesicPolar d ρ)‖ ^ 2 = Real.tanh (d / 2) ^ 2 := by
  rw [discCoe_geodesicPolar, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    sq_abs]

/-- The speed of a path in geodesic polar coordinates. -/
theorem sq_density_deriv_geodesicPolar {d ρ : ℝ → ℝ} {d' ρ' t : ℝ} (hd : HasDerivAt d d' t)
    (hρ : HasDerivAt ρ ρ' t) :
    (2 / (1 - ‖discCoe (geodesicPolar (d t) (ρ t))‖ ^ 2) *
      ‖deriv (fun s ↦ discCoe (geodesicPolar (d s) (ρ s))) t‖) ^ 2 =
      d' ^ 2 + Real.sinh (d t) ^ 2 * ρ' ^ 2 := by
  rw [(hasDerivAt_discCoe_geodesicPolar hd hρ).deriv, mul_pow, norm_sq_deriv_polar,
    norm_discCoe_geodesicPolar_sq, density_identity]

/-- **The coefficients of the metric in geodesic polar coordinates.** The vector `a ∂/∂d + b ∂/∂ρ`
has at `(d, ρ)` the squared length `a² + sinh² d b²`. -/
theorem sq_density_geodesicPolar (d ρ a b : ℝ) :
    (2 / (1 - ‖discCoe (geodesicPolar d ρ)‖ ^ 2) *
      ‖(a : ℂ) * deriv (fun s ↦ discCoe (geodesicPolar s ρ)) d +
        b * deriv (fun s ↦ discCoe (geodesicPolar d s)) ρ‖) ^ 2 =
      a ^ 2 + Real.sinh d ^ 2 * b ^ 2 := by
  have h1 := (hasDerivAt_discCoe_geodesicPolar (hasDerivAt_id' d) (hasDerivAt_const d ρ)).deriv
  have h2 := (hasDerivAt_discCoe_geodesicPolar (hasDerivAt_const ρ d) (hasDerivAt_id' ρ)).deriv
  have h3 : (a : ℂ) * (((1 / Real.cosh (d / 2) ^ 2 * (1 / 2) : ℝ) +
        Real.tanh (d / 2) * (0 : ℝ) * I) * exp (ρ * I)) +
      b * (((1 / Real.cosh (d / 2) ^ 2 * (0 / 2) : ℝ) + Real.tanh (d / 2) * (1 : ℝ) * I) *
        exp (ρ * I)) =
      ((1 / Real.cosh (d / 2) ^ 2 * (a / 2) : ℝ) + Real.tanh (d / 2) * (b : ℝ) * I) *
        exp (ρ * I) := by
    push_cast
    ring
  rw [h1, h2, h3, mul_pow, norm_sq_deriv_polar, norm_discCoe_geodesicPolar_sq, density_identity]

/-- **The distance in geodesic polar coordinates**, the law of cosines at the centre. -/
theorem cosh_dist_geodesicPolar (d₁ ρ₁ d₂ ρ₂ : ℝ) :
    Real.cosh (dist (geodesicPolar d₁ ρ₁) (geodesicPolar d₂ ρ₂)) =
      Real.cosh d₁ * Real.cosh d₂ - Real.sinh d₁ * Real.sinh d₂ * Real.cos (ρ₁ - ρ₂) := by
  have key (d : ℝ) : 1 - ‖discCoe (geodesicPolar d 0)‖ ^ 2 = 1 / Real.cosh (d / 2) ^ 2 := by
    rw [norm_discCoe_geodesicPolar_sq, Real.one_sub_tanh_sq]
  have h1 : ‖discCoe (geodesicPolar d₁ ρ₁) - discCoe (geodesicPolar d₂ ρ₂)‖ ^ 2 =
      Real.tanh (d₁ / 2) ^ 2 + Real.tanh (d₂ / 2) ^ 2 -
        2 * Real.tanh (d₁ / 2) * Real.tanh (d₂ / 2) * Real.cos (ρ₁ - ρ₂) := by
    rw [discCoe_geodesicPolar, discCoe_geodesicPolar, ← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im]
    rw [Real.cos_sub]
    linear_combination Real.tanh (d₁ / 2) ^ 2 * Real.cos_sq_add_sin_sq ρ₁ +
      Real.tanh (d₂ / 2) ^ 2 * Real.cos_sq_add_sin_sq ρ₂
  have h2 (d : ℝ) : Real.cosh d = 2 * Real.cosh (d / 2) ^ 2 - 1 := by
    have h := Real.cosh_two_mul (d / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [Real.cosh_sq_sub_sinh_sq (d / 2)]
  have h3 (d : ℝ) : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
    rw [← Real.sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hc₁ := (Real.cosh_pos (d₁ / 2)).ne'
  have hc₂ := (Real.cosh_pos (d₂ / 2)).ne'
  rw [dist_eq_two_mul_hyperbolicDist, cosh_two_mul_hyperbolicDist (norm_discCoe_lt_one _)
    (norm_discCoe_lt_one _), h1, norm_discCoe_geodesicPolar_sq, norm_discCoe_geodesicPolar_sq,
    Real.one_sub_tanh_sq, Real.one_sub_tanh_sq, h2 d₁, h2 d₂, h3 d₁, h3 d₂,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination -2 * Real.cosh (d₂ / 2) ^ 2 * Real.cosh_sq_sub_sinh_sq (d₁ / 2) -
    2 * Real.cosh (d₁ / 2) ^ 2 * Real.cosh_sq_sub_sinh_sq (d₂ / 2)

/-! ### Lengths -/

/-- **The length of a path in geodesic polar coordinates** is `∫ √(d'² + sinh² d ρ'²)`. -/
theorem eVariationOn_geodesicPolar {d ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ContDiffOn ℝ 1 d (Icc a b)) (hρ : ContDiffOn ℝ 1 ρ (Icc a b)) :
    eVariationOn (fun t ↦ geodesicPolar (d t) (ρ t)) (Icc a b) =
      ∫⁻ t in Ioc a b,
        ENNReal.ofReal √(deriv d t ^ 2 + Real.sinh (d t) ^ 2 * deriv ρ t ^ 2) := by
  have h1 : ContDiffOn ℝ 1 (discCoe ∘ fun t ↦ geodesicPolar (d t) (ρ t)) (Icc a b) := by
    have h2 : (discCoe ∘ fun t ↦ geodesicPolar (d t) (ρ t)) = fun t ↦
        ((Real.sinh (d t / 2) / Real.cosh (d t / 2) : ℝ) : ℂ) * exp (ρ t * I) :=
      funext fun t ↦ by
        rw [Function.comp_apply, discCoe_geodesicPolar, Real.tanh_eq_sinh_div_cosh]
    rw [h2]
    have h3 : ContDiffOn ℝ 1 (fun t ↦ Real.sinh (d t / 2) / Real.cosh (d t / 2)) (Icc a b) :=
      (Real.contDiff_sinh.comp_contDiffOn (hd.div_const 2)).div
        (Real.contDiff_cosh.comp_contDiffOn (hd.div_const 2)) fun t _ ↦ (Real.cosh_pos _).ne'
    exact (ofRealCLM.contDiff.comp_contDiffOn h3).mul
      (((ofRealCLM.contDiff.comp_contDiffOn hρ).mul contDiffOn_const).cexp)
  have h4 : ContinuousOn (fun t ↦ geodesicPolar (d t) (ρ t)) (Icc a b) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact isEmbedding_discCoe.continuous_iff.2 (continuousOn_iff_continuous_domRestrict.1
      h1.continuousOn)
  rw [eVariationOn_poincareDisc_eq_lintegral h4 (.of hab h1),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h5 : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have h6 := sq_density_deriv_geodesicPolar
    ((hd.contDiffAt h5).differentiableAt one_ne_zero).hasDerivAt
    ((hρ.contDiffAt h5).differentiableAt one_ne_zero).hasDerivAt
  have h7 : 0 ≤ 2 / (1 - ‖discCoe (geodesicPolar (d t) (ρ t))‖ ^ 2) := by
    have := norm_discCoe_lt_one (geodesicPolar (d t) (ρ t))
    exact div_nonneg zero_le_two (by nlinarith [norm_nonneg (discCoe (geodesicPolar (d t) (ρ t)))])
  rw [← h6, Real.sqrt_sq (mul_nonneg h7 (norm_nonneg _)), ENNReal.ofReal_mul h7, ofReal_norm]
  rfl

/-- **The length of a circle.** The circle of radius `d` in the hyperbolic plane has the length
`2 π sinh d`. -/
theorem eVariationOn_circle {d : ℝ} (hd : 0 ≤ d) :
    eVariationOn (fun ρ ↦ geodesicPolar d ρ) (Icc 0 (2 * Real.pi)) =
      ENNReal.ofReal (2 * Real.pi * Real.sinh d) := by
  have h := eVariationOn_geodesicPolar (d := fun _ ↦ d) (ρ := fun t ↦ t) Real.two_pi_pos.le
    contDiffOn_const contDiffOn_id
  simp only [deriv_const, deriv_id'', one_pow, mul_one, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (Real.sinh_nonneg_iff.2 hd)] at h
  rw [h, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le]

end TopComb.HyperbolicPlane
