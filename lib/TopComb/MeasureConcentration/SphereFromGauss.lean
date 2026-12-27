module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Norm
public import TopComb.MeasureConcentration.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Concentration on the sphere around the mean, from the Gaussian measure

Let `f` be a function on the unit sphere of a Euclidean space of dimension `n`, with Lipschitz
constant `K` and mean `0`. Then `|f| ≤ √2 K`, and the function `x ↦ ‖x‖ f(x / ‖x‖)` has the
Lipschitz constant `√3 K`. The direction and the norm of a Gaussian vector are independent, and the
mean of the norm is at least `√(n / 2)`. So the concentration of the Gaussian measure passes to the
sphere, by Jensen's inequality for the norm.

* `TopComb.lipschitzWith_norm_mul_sphereDirection`: the Lipschitz constant of the extension.
* `TopComb.hasSubgaussianMGF_uniformSphereMeasure`: a function on the sphere with Lipschitz constant
  `K` is sub-Gaussian around its mean with the constant `6 K² / n`.
* `TopComb.uniformSphereMeasure_le_abs_sub_integral`: `|f - E f| ≥ t` with probability at most
  `2 exp (-n t² / (12 K²))`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
* V. D. Milman, G. Schechtman, *Asymptotic theory of finite dimensional normed spaces*, Lecture
  Notes in Mathematics 1200, Springer, 1986, Appendix V.
-/

@[expose] public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti TauCeti.Probability

open scoped ENNReal NNReal RealInnerProductSpace

namespace TopComb

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The distance of two points in terms of their norms and directions. -/
private theorem norm_sub_sq_polar (e : sphere (0 : E) 1) (x y : E) :
    ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 +
      ‖x‖ * ‖y‖ * ‖(sphereDirection e x : E) - sphereDirection e y‖ ^ 2 := by
  have hu : ∀ z, ‖(sphereDirection e z : E)‖ = 1 := fun z => mem_sphere_zero_iff_norm.1
    (sphereDirection e z).2
  have hx := norm_smul_sphereDirection e x
  have hy := norm_smul_sphereDirection e y
  have h1 : ⟪x, y⟫ = ‖x‖ * ‖y‖ * ⟪(sphereDirection e x : E), sphereDirection e y⟫ := by
    conv_lhs => rw [← hx, ← hy]
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  rw [norm_sub_sq_real, norm_sub_sq_real, hu, hu, h1]
  ring

/-- If `f` has the Lipschitz constant `K` on the sphere and `|f| ≤ √2 K`, then the extension
`x ↦ ‖x‖ f(x / ‖x‖)` has the Lipschitz constant `√3 K`. -/
theorem lipschitzWith_norm_mul_sphereDirection (e : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (hb : ∀ u, |f u| ≤ √2 * K) :
    LipschitzWith (NNReal.sqrt 3 * K) fun x => ‖x‖ * f (sphereDirection e x) := by
  have key : ∀ x y : E, ‖y‖ ≤ ‖x‖ →
      |‖x‖ * f (sphereDirection e x) - ‖y‖ * f (sphereDirection e y)| ≤ √3 * K * ‖x - y‖ := by
    intro x y hxy
    set u := sphereDirection e x
    set v := sphereDirection e y
    have h1 : ‖x‖ * f u - ‖y‖ * f v = (‖x‖ - ‖y‖) * f u + ‖y‖ * (f u - f v) := by ring
    have h2 : |f u - f v| ≤ K * ‖(u : E) - v‖ := by
      have := hf.dist_le_mul u v
      rwa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at this
    have h3 : |‖x‖ * f u - ‖y‖ * f v| ≤ K * (√2 * (‖x‖ - ‖y‖) + ‖y‖ * ‖(u : E) - v‖) := by
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hxy), abs_norm]
      have h4 := mul_le_mul_of_nonneg_left (hb u) (sub_nonneg.2 hxy)
      have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg y)
      linarith
    have h6 : √2 * (‖x‖ - ‖y‖) + ‖y‖ * ‖(u : E) - v‖ ≤ √3 * ‖x - y‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow √3, Real.sq_sqrt (by norm_num), norm_sub_sq_polar e x y]
      have h7 : (√2 * (‖x‖ - ‖y‖) + ‖y‖ * ‖(u : E) - v‖) ^ 2 ≤
          3 * ((‖x‖ - ‖y‖) ^ 2 + (‖y‖ * ‖(u : E) - v‖) ^ 2) := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖ - √2 * (‖y‖ * ‖(u : E) - v‖)),
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have h8 : (‖y‖ * ‖(u : E) - v‖) ^ 2 ≤ ‖x‖ * ‖y‖ * ‖(u : E) - v‖ ^ 2 := by
        rw [mul_pow, sq ‖y‖]
        gcongr
      linarith
    refine h3.trans ((mul_le_mul_of_nonneg_left h6 K.2).trans (le_of_eq ?_))
    change (K : ℝ) * _ = _
    ring
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm]
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact key x y h
  · rw [abs_sub_comm, norm_sub_rev]
    exact key y x h

end Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : sphere (0 : E) 1 → ℝ} {K : ℝ≥0}

/-- A Lipschitz function on the sphere is integrable for the uniform measure. -/
theorem integrable_uniformSphereMeasure_of_lipschitzWith (hf : LipschitzWith K f) :
    Integrable f (uniformSphereMeasure E) :=
  hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace f)

/-- The mean distance from a point of the sphere is at most `√2`. -/
theorem integral_dist_uniformSphereMeasure_le [Nontrivial E] (x : sphere (0 : E) 1) :
    ∫ y, dist x y ∂uniformSphereMeasure E ≤ √2 := by
  have hn : ∀ x : sphere (0 : E) 1, ‖(x : E)‖ = 1 := fun x => mem_sphere_zero_iff_norm.1 x.2
  have hi : Integrable (fun y : sphere (0 : E) 1 => ⟪(x : E), y⟫) (uniformSphereMeasure E) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hi1 : Integrable (fun y : sphere (0 : E) 1 => (y : E)) (uniformSphereMeasure E) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have h0 : ∫ y : sphere (0 : E) 1, ⟪(x : E), y⟫ ∂uniformSphereMeasure E = 0 := by
    rw [integral_inner hi1, integral_coe_uniformSphereMeasure, inner_zero_right]
  have h1 : ∀ y : sphere (0 : E) 1, dist x y ≤ √2 - √2 / 2 * ⟪(x : E), y⟫ := fun y => by
    have h2 : dist x y ^ 2 = 2 - 2 * ⟪(x : E), y⟫ := by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hn, hn]
      ring
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h4 : 0 < √2 := by positivity
    have h5 : ⟪(x : E), (y : E)⟫ = (2 - dist x y ^ 2) / 2 := by linarith
    rw [h5]
    refine le_of_mul_le_mul_left ?_ h4
    nlinarith [sq_nonneg (dist x y - √2)]
  refine (integral_mono (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (.of_compactSpace _)) ((integrable_const _).sub (hi.const_mul _)) h1).trans (le_of_eq ?_)
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, h0]
  simp

/-- A function with Lipschitz constant `K` on the sphere differs from its mean by at most `√2 K`. -/
theorem abs_sub_integral_uniformSphereMeasure_le [Nontrivial E] (hf : LipschitzWith K f)
    (x : sphere (0 : E) 1) : |f x - ∫ y, f y ∂uniformSphereMeasure E| ≤ √2 * K := by
  have hi := integrable_uniformSphereMeasure_of_lipschitzWith hf
  have h1 : f x - ∫ y, f y ∂uniformSphereMeasure E =
      ∫ y, (f x - f y) ∂uniformSphereMeasure E := by
    rw [integral_sub (integrable_const _) hi]
    simp
  have hd : Integrable (fun y => K * dist x y) (uniformSphereMeasure E) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hd (.of_forall fun y => ?_)).trans ?_
  · rw [← dist_eq_norm]
    exact hf.dist_le_mul x y
  · rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (integral_dist_uniformSphereMeasure_le x) K.2

/-- **Concentration on the sphere around the mean** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.2). A function with Lipschitz constant `K` on the unit sphere of an `n`-dimensional space
is sub-Gaussian around its mean with the constant `6 K² / n`. -/
theorem hasSubgaussianMGF_uniformSphereMeasure [Nontrivial E] (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂uniformSphereMeasure E) (6 * K ^ 2 / finrank ℝ E)
      (uniformSphereMeasure E) := by
  set P := uniformSphereMeasure E with hP
  set g : sphere (0 : E) 1 → ℝ := fun x => f x - ∫ y, f y ∂P with hgdef
  have hg : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [hgdef] using hf.dist_le_mul x y
  have hgi : Integrable g P := integrable_uniformSphereMeasure_of_lipschitzWith hg
  have hg0 : ∫ x, g x ∂P = 0 := by
    rw [hgdef, integral_sub (integrable_uniformSphereMeasure_of_lipschitzWith hf)
      (integrable_const _)]
    simp [← hP]
  have hexp : ∀ l : ℝ, Integrable (fun x => Real.exp (l * g x)) P := fun l =>
    Continuous.integrable_of_hasCompactSupport (by have := hg.continuous; fun_prop)
      (.of_compactSpace _)
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  set χ := chiMeasure (finrank ℝ E) 1 with hχ
  have : IsProbabilityMeasure χ := isProbabilityMeasure_chiMeasure (by positivity) one_pos
  set R := ∫ r, r ∂χ with hR
  have hR1 : √((finrank ℝ E : ℝ) / 2) ≤ R := by
    rw [← one_mul √_]
    exact mul_sqrt_div_two_le_integral_id_chiMeasure hn1 zero_le_one
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR1
  have hRi : Integrable (fun r : ℝ => r) χ := by
    by_contra h
    rw [hR, integral_undef h] at hR0
    exact lt_irrefl _ hR0
  set G : E → ℝ := fun x => ‖x‖ * g (sphereDirection e x) with hG
  have hGL : LipschitzWith (NNReal.sqrt 3 * K) G :=
    lipschitzWith_norm_mul_sphereDirection e hg fun u =>
      abs_sub_integral_uniformSphereMeasure_le hf u
  have hlaw := stdGaussian_map_sphereDirection_prod_norm e
  rw [← hP, ← hχ] at hlaw
  have hΦ : Measurable fun x : E => (sphereDirection e x, ‖x‖) :=
    (measurable_sphereDirection e).prodMk measurable_norm
  have hgm : Measurable g := hg.continuous.measurable
  -- the mean of the extension is `0`
  have hG0 : ∫ x, G x ∂stdGaussian E = 0 := by
    have h1 : ∫ x, G x ∂stdGaussian E = ∫ z, z.2 * g z.1 ∂P.prod χ := by
      rw [← hlaw, integral_map hΦ.aemeasurable (by fun_prop)]
    rw [h1, ← integral_prod_swap]
    exact (integral_prod_mul (fun r : ℝ => r) g).trans (by rw [hg0, mul_zero])
  have hsub := hasSubgaussianMGF_stdGaussian hGL
  simp only [hG0, sub_zero] at hsub
  -- Jensen's inequality for the norm
  have key : ∀ l : ℝ, ∫ u, Real.exp (l * R * g u) ∂P ≤ mgf G (stdGaussian E) l := by
    intro l
    have h1 : Integrable (fun z : sphere (0 : E) 1 × ℝ => Real.exp (l * (z.2 * g z.1)))
        (P.prod χ) := by
      rw [← hlaw, integrable_map_measure (by fun_prop) hΦ.aemeasurable]
      exact hsub.integrable_exp_mul l
    have h2 : mgf G (stdGaussian E) l = ∫ u, ∫ r, Real.exp (l * (r * g u)) ∂χ ∂P := by
      rw [← integral_prod _ h1, ← hlaw, integral_map hΦ.aemeasurable (by fun_prop)]
      rfl
    rw [h2]
    refine integral_mono_ae (hexp _) h1.integral_prod_left ?_
    filter_upwards [h1.prod_right_ae] with u hu
    have h3 : ∀ r : ℝ, Real.exp (l * R * g u) * (1 + l * g u * (r - R)) ≤
        Real.exp (l * (r * g u)) := fun r => by
      have h4 := Real.add_one_le_exp (l * g u * (r - R))
      have h5 : l * (r * g u) = l * R * g u + l * g u * (r - R) := by ring
      rw [h5, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    have h6 : Integrable (fun r : ℝ => l * g u * (r - R)) χ :=
      (hRi.sub (integrable_const _)).const_mul _
    refine le_of_eq_of_le ?_ (integral_mono (((integrable_const (1 : ℝ)).add h6).const_mul _) hu h3)
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (integrable_const _) h6, integral_const_mul,
      integral_sub hRi (integrable_const _)]
    simp [← hR]
  refine ⟨hexp, fun l => ?_⟩
  have h1 := (key (l / R)).trans (hsub.mgf_le (l / R))
  rw [div_mul_cancel₀ _ hR0.ne'] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  push_cast
  rw [mul_pow, Real.sq_sqrt (by norm_num), div_pow]
  have h2 : (finrank ℝ E : ℝ) / 2 ≤ R ^ 2 := by
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ (finrank ℝ E : ℝ) / 2 by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR1 2
  have h3 : l ^ 2 / R ^ 2 ≤ l ^ 2 * (2 / finrank ℝ E) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h2
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 3 * (K : ℝ) ^ 2 by positivity)
  refine (div_le_div_of_nonneg_right h4 two_pos.le).trans (le_of_eq ?_)
  ring

/-- **Concentration on the sphere around the mean**, tails: `|f - E f| ≥ t` with probability at most
`2 exp (-n t² / (12 K²))`. -/
theorem uniformSphereMeasure_le_abs_sub_integral [Nontrivial E] (hf : LipschitzWith K f) {t : ℝ}
    (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | t ≤ |f x - ∫ y, f y ∂uniformSphereMeasure E|} ≤
      2 * Real.exp (-t ^ 2 * finrank ℝ E / (12 * K ^ 2)) := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have h := (hasSubgaussianMGF_uniformSphereMeasure hf).measure_ge_le ht
  have h' := (hasSubgaussianMGF_uniformSphereMeasure hf).neg.measure_ge_le ht
  have he : -t ^ 2 / (2 * ((6 * K ^ 2 / finrank ℝ E : ℝ≥0) : ℝ)) =
      -t ^ 2 * finrank ℝ E / (12 * K ^ 2) := by
    push_cast
    rcases eq_or_ne (K : ℝ) 0 with hK | hK
    · simp [hK]
    · field_simp
      ring
  rw [he] at h h'
  have h1 : {x | t ≤ |f x - ∫ y, f y ∂uniformSphereMeasure E|} ⊆
      {x | t ≤ f x - ∫ y, f y ∂uniformSphereMeasure E} ∪
        {x | t ≤ (-fun x => f x - ∫ y, f y ∂uniformSphereMeasure E) x} := fun x hx =>
    le_abs.1 (show t ≤ |f x - ∫ y, f y ∂uniformSphereMeasure E| from hx)
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end TopComb
