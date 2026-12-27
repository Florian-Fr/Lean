module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.SineRatio
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Moments.SubGaussian
import TopComb.Gaussian.Marginal

/-!
# One-dimensional marginals of the uniform measure on the sphere

Let `x` be a random point of the unit sphere in a space of dimension `n`, and let `v` be a unit
vector. The variable `√n ⟪v, x⟫` has mean `0` and variance `1`, and its moment generating function
is at most that of a standard normal variable. For the proof write a standard Gaussian vector as the
product of its length `R` and its direction. The function `cosh (a √s)` is convex in `s`, and
`E R² = n`, so Jensen's inequality compares `E cosh (a R)` with `cosh (a √n)`.

## Main results

* `add_le_cosh_mul`: the tangent inequality for `cosh (a √s)`.
* `hasSubgaussianMGF_sqrt_mul_inner_uniformSphereMeasure`:
  `E exp (t √n ⟪v, x⟫) ≤ exp (t² / 2)`.
* `integral_sq_sqrt_mul_inner_uniformSphereMeasure`: `E (√n ⟪v, x⟫)² = 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.2.
-/

public section

open MeasureTheory ProbabilityTheory Metric Module Real TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace TopComb

/-! ### The tangent inequality -/

private theorem sinh_mul_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : y * sinh x ≤ x * sinh y := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  have hy : 0 < y := hx0.trans_le hxy
  have h := sinh_mul_le_mul_sinh (t := x / y) (by positivity) ((div_le_one hy).2 hxy) hy.le
  rw [div_mul_cancel₀ _ hy.ne'] at h
  calc y * sinh x ≤ y * (x / y * sinh y) := by gcongr
    _ = x * sinh y := by field_simp

private theorem add_le_cosh_aux {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) :
    cosh w + (u ^ 2 - w ^ 2) * (sinh w / (2 * w)) ≤ cosh u := by
  set c := sinh w / (2 * w) with hc
  let F : ℝ → ℝ := fun x => cosh x - x ^ 2 * c
  have hF : ∀ x, HasDerivAt F (sinh x - 2 * x * c) x := fun x => by
    simpa using (hasDerivAt_cosh x).fun_sub ((hasDerivAt_pow 2 x).mul_const c)
  have hd : ∀ x, w * (sinh x - 2 * x * c) = w * sinh x - x * sinh w := fun x => by
    rw [hc]; field_simp
  have key : F w ≤ F u := by
    rcases le_total w u with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Icc w u)
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
        (fun x _ => (hF x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
      rw [interior_Icc] at hx
      rw [(hF x).deriv]
      refine nonneg_of_mul_nonneg_right ?_ hw
      rw [hd]
      linarith [sinh_mul_le hw.le hx.1.le]
    · refine antitoneOn_of_deriv_nonpos (convex_Icc u w)
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
        (fun x _ => (hF x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
      rw [interior_Icc] at hx
      rw [(hF x).deriv]
      refine nonpos_of_mul_nonpos_right ?_ hw
      rw [hd]
      linarith [sinh_mul_le (hu.trans hx.1.le) hx.2.le]
  simp only [F] at key
  linarith

/-- **The tangent of `s ↦ cosh (a √s)`.** This function is convex, so for `r, s ≥ 0`, `s ≠ 0`, one
has `cosh (a r) ≥ cosh (a s) + (r² - s²) a sinh (a s) / (2 s)`. -/
theorem add_le_cosh_mul (a : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    cosh (a * s) + (r ^ 2 - s ^ 2) * (a * sinh (a * s) / (2 * s)) ≤ cosh (a * r) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have ha' : 0 < |a| := abs_pos.2 ha
  have h := add_le_cosh_aux (u := |a| * r) (w := |a| * s) (by positivity) (by positivity)
  have h1 : ∀ x, cosh (|a| * x) = cosh (a * x) := fun x => by
    rcases abs_choice a with h | h <;> simp [h]
  have h2 : ((|a| * r) ^ 2 - (|a| * s) ^ 2) * (sinh (|a| * s) / (2 * (|a| * s))) =
      (r ^ 2 - s ^ 2) * (a * sinh (a * s) / (2 * s)) := by
    have h3 : |a| * sinh (|a| * s) = a * sinh (a * s) := by
      rcases abs_choice a with h | h <;> simp [h]
    rw [← h3]
    field_simp
  rwa [h1, h1, h2] at h

/-! ### The marginals -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of an odd function over the sphere is zero. -/
private theorem integral_odd_eq_zero {h : sphere (0 : E) 1 → ℝ} (hm : Measurable h)
    (hodd : ∀ x y : sphere (0 : E) 1, (y : E) = -x → h y = -h x) :
    ∫ x, h x ∂uniformSphereMeasure E = 0 := by
  have h1 := (LinearIsometryEquiv.neg ℝ (E := E)).map_uniformSphereMeasure
  have h2 : ∫ x, h x ∂uniformSphereMeasure E = -∫ x, h x ∂uniformSphereMeasure E := by
    conv_lhs => rw [← h1]
    rw [integral_map (Measurable.aemeasurable (Measurable.subtype_mk (by fun_prop)))
      hm.aestronglyMeasurable, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x => hodd _ _ (by simp [Subtype.map]))
  linarith

/-- The mean of `cosh (t √n ⟪v, x⟫)` over the sphere is at most `exp (t² / 2)`. -/
private theorem integral_cosh_le [Nontrivial E] {v : E} (hv : ‖v‖ = 1) (t : ℝ) :
    ∫ x : sphere (0 : E) 1, cosh (t * ⟪v, (x : E)⟫ * √(finrank ℝ E)) ∂uniformSphereMeasure E ≤
      exp (t ^ 2 / 2) := by
  set P := uniformSphereMeasure E
  set χ := chiMeasure (finrank ℝ E) 1
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have hs : 0 < √(finrank ℝ E : ℝ) := sqrt_pos.2 hn
  have hχ : IsProbabilityMeasure χ := isProbabilityMeasure_chiMeasure hn.le one_pos
  let e : sphere (0 : E) 1 := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  let h : sphere (0 : E) 1 → ℝ := fun x => cosh (t * ⟪v, (x : E)⟫ * √(finrank ℝ E))
  let k : sphere (0 : E) 1 → ℝ := fun x =>
    t * ⟪v, (x : E)⟫ * sinh (t * ⟪v, (x : E)⟫ * √(finrank ℝ E)) / (2 * √(finrank ℝ E))
  have hh : Integrable h P :=
    (show Continuous h by fun_prop).integrable_of_hasCompactSupport (.of_compactSpace h)
  have hk : Integrable k P :=
    (show Continuous k by fun_prop).integrable_of_hasCompactSupport (.of_compactSpace k)
  have hr : Integrable (fun r : ℝ => r ^ 2 - finrank ℝ E) χ :=
    (integrable_pow_chiMeasure _ _ 2).sub (integrable_const _)
  -- the direction and the length of a Gaussian vector are independent
  let Φ : E → sphere (0 : E) 1 × ℝ := fun x => (sphereDirection e x, ‖x‖)
  have hΦ : Measurable Φ := (measurable_sphereDirection e).prodMk measurable_norm
  have hmap : (stdGaussian E).map Φ = P.prod χ := stdGaussian_map_sphereDirection_prod_norm e
  let H : sphere (0 : E) 1 × ℝ → ℝ := fun z => h z.1 + k z.1 * (z.2 ^ 2 - finrank ℝ E)
  have hH : Integrable H (P.prod χ) := (hh.comp_fst χ).add (hk.mul_prod hr)
  have hHint : ∫ z, H z ∂P.prod χ = ∫ x, h x ∂P := by
    rw [integral_add (hh.comp_fst χ) (hk.mul_prod hr),
      integral_prod_mul k fun r : ℝ => r ^ 2 - finrank ℝ E, integral_fun_fst,
      integral_sub (integrable_pow_chiMeasure _ _ 2) (integrable_const _),
      integral_sq_chiMeasure hn.le one_pos]
    simp
  -- the Gaussian side
  have hlaw : HasLaw (fun x : E => ⟪v, x⟫) (gaussianReal 0 1) (stdGaussian E) :=
    ⟨by fun_prop, Gaussian.stdGaussian_map_inner hv⟩
  have hsub := hlaw.hasSubgaussianMGF
  have hG : Integrable (fun x : E => cosh (t * ⟪v, x⟫)) (stdGaussian E) := by
    refine (((hsub.integrable_exp_mul t).add (hsub.integrable_exp_mul (-t))).div_const 2).congr ?_
    exact .of_forall fun ω => by simp [cosh_eq]
  have hGint : ∫ x : E, cosh (t * ⟪v, x⟫) ∂stdGaussian E ≤ exp (t ^ 2 / 2) := by
    have h3 := hsub.mgf_le t
    have h4 := hsub.mgf_le (-t)
    simp only [mgf, NNReal.coe_one, one_mul, neg_sq] at h3 h4
    simp only [cosh_eq, ← neg_mul]
    rw [integral_div, integral_add (hsub.integrable_exp_mul t) (hsub.integrable_exp_mul (-t))]
    linarith
  calc ∫ x, h x ∂P = ∫ x, H (Φ x) ∂stdGaussian E := by
        rw [← hHint, ← hmap, integral_map hΦ.aemeasurable (by rw [hmap]; exact hH.1)]
    _ ≤ ∫ x : E, cosh (t * ⟪v, x⟫) ∂stdGaussian E := by
        refine integral_mono ?_ hG fun x => ?_
        · rw [← hmap] at hH
          exact (integrable_map_measure hH.1 hΦ.aemeasurable).1 hH
        · have h5 := add_le_cosh_mul (t * ⟪v, (sphereDirection e x : E)⟫) (norm_nonneg x) hs
          rw [sq_sqrt hn.le] at h5
          have h6 : t * ⟪v, (sphereDirection e x : E)⟫ * ‖x‖ = t * ⟪v, x⟫ := by
            conv_rhs => rw [← norm_smul_sphereDirection e x, real_inner_smul_right]
            ring
          rw [h6] at h5
          simp only [H, Φ, h, k]
          linarith
    _ ≤ _ := hGint

/-- **The marginals of the sphere are sub-Gaussian with matching variance.** Let `x` be a random
point of the unit sphere of a space of dimension `n`, and let `v` be a unit vector. Then
`E exp (t √n ⟪v, x⟫) ≤ exp (t² / 2)` for all `t`. -/
theorem hasSubgaussianMGF_sqrt_mul_inner_uniformSphereMeasure [Nontrivial E] {v : E}
    (hv : ‖v‖ = 1) :
    HasSubgaussianMGF (fun x : sphere (0 : E) 1 => √(finrank ℝ E) * ⟪v, (x : E)⟫) 1
      (uniformSphereMeasure E) := by
  have hc : ∀ f : sphere (0 : E) 1 → ℝ, Continuous f → Integrable f (uniformSphereMeasure E) :=
    fun f hf => hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  refine ⟨fun t => hc _ (by fun_prop), fun t => ?_⟩
  have h1 : ∀ x : sphere (0 : E) 1, exp (t * (√(finrank ℝ E) * ⟪v, (x : E)⟫)) =
      cosh (t * ⟪v, (x : E)⟫ * √(finrank ℝ E)) + sinh (t * ⟪v, (x : E)⟫ * √(finrank ℝ E)) :=
    fun x => by
      rw [cosh_add_sinh]
      congr 1
      ring
  rw [mgf]
  simp only [h1, NNReal.coe_one, one_mul]
  rw [integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    integral_odd_eq_zero (h := fun x : sphere (0 : E) 1 => sinh (t * ⟪v, (x : E)⟫ * √(finrank ℝ E)))
      (by fun_prop) fun x y hxy => by simp [hxy], add_zero]
  exact integral_cosh_le hv t

/-- The variable `√n ⟪v, x⟫` on the unit sphere of a space of dimension `n` has variance `1`. -/
theorem integral_sq_sqrt_mul_inner_uniformSphereMeasure [Nontrivial E] {v : E} (hv : ‖v‖ = 1) :
    ∫ x : sphere (0 : E) 1, (√(finrank ℝ E) * ⟪v, (x : E)⟫) ^ 2 ∂uniformSphereMeasure E = 1 := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have h := integral_inner_mul_inner_uniformSphereMeasure v v
  rw [real_inner_self_eq_norm_sq, hv, one_pow] at h
  simp only [mul_pow, sq_sqrt hn.le]
  rw [integral_const_mul]
  simp only [sq, h]
  field_simp

end TopComb
