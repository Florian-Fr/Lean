module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TopComb.MeasureConcentration.Basic

/-!
# Concentration of the Gaussian measure by the inequality of Prékopa and Leindler

Let `γ` be the standard Gaussian measure of a Euclidean space. The inequality of Prékopa and
Leindler, applied to the density of `γ`, gives the following: if
`F x ^ (1 - θ) * G y ^ θ ≤ D * exp (θ (1 - θ) ‖x - y‖² / 2)` for all `x` and `y`, then
`(∫ F dγ) ^ (1 - θ) * (∫ G dγ) ^ θ ≤ D`. Two choices of `F` and `G` yield concentration for sets and
for Lipschitz functions.

* `TopComb.lintegral_rpow_mul_lintegral_rpow_stdGaussian_le`: the inequality above.
* `TopComb.stdGaussian_mul_le`: `γ A * γ B ≤ exp (-t² / 4)` for sets at distance at least `t`; the
  form `TopComb.stdGaussian_rpow_mul_le` has a free parameter `θ`.
* `TopComb.stdGaussian_mul_lintegral_exp_infDist_le`: `γ A * ∫ exp (d(x, A)² / 4) dγ ≤ 1`.
* `TopComb.hasConcentration_stdGaussian`: concentration with the bound `2 exp (-t² / 4)`;
  `TopComb.stdGaussian_compl_cthickening_le` has exponents arbitrarily close to `-t² / 2`.
* `TopComb.hasSubgaussianMGF_stdGaussian`: a function with Lipschitz constant `K` is sub-Gaussian
  around its mean with the constant `K²`. The constant is the best possible one, as the linear
  functions show. The tails are `TopComb.stdGaussian_integral_add_le` and
  `TopComb.stdGaussian_le_abs_sub_integral`.

## References

* K. Ball, *An elementary introduction to modern convex geometry*, in: Flavors of Geometry, MSRI
  Publ. 31 (1997), 1–58.
* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 14.2.2 and the notes to Section 14.2.
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability

open scoped ENNReal NNReal RealInnerProductSpace

namespace TopComb

/-- The convexity defect of the squared norm. -/
private theorem norm_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (θ : ℝ) :
    ‖(1 - θ) • x + θ • y‖ ^ 2 =
      (1 - θ) * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 - θ * (1 - θ) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The inequality of Prékopa and Leindler for the Gaussian measure.** Let `0 < θ < 1`. If
`F x ^ (1 - θ) * G y ^ θ ≤ D * exp (θ (1 - θ) ‖x - y‖² / 2)` for all `x` and `y`, then
`(∫ F dγ) ^ (1 - θ) * (∫ G dγ) ^ θ ≤ D`. -/
theorem lintegral_rpow_mul_lintegral_rpow_stdGaussian_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {F G : E → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) {D : ℝ≥0∞}
    (h : ∀ x y, F x ^ (1 - θ) * G y ^ θ ≤
      D * ENNReal.ofReal (Real.exp (θ * (1 - θ) * ‖x - y‖ ^ 2 / 2))) :
    (∫⁻ x, F x ∂stdGaussian E) ^ (1 - θ) * (∫⁻ x, G x ∂stdGaussian E) ^ θ ≤ D := by
  set c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  set ρ : E → ℝ≥0∞ := fun x => ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2)) with hρ
  have hρm : Measurable ρ := by fun_prop
  have hγ : stdGaussian E = volume.withDensity ρ := stdGaussian_eq_withDensity_norm E
  have hprob : ∫⁻ x, ρ x ∂(volume : Measure E) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hγ, measure_univ]
  have h1' : 0 < 1 - θ := by linarith
  have hid : ∀ x y : E, ρ x ^ (1 - θ) * ρ y ^ θ *
      ENNReal.ofReal (Real.exp (θ * (1 - θ) * ‖x - y‖ ^ 2 / 2)) =
        ρ ((1 - θ) • x + θ • y) := by
    intro x y
    simp only [hρ]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hc0.le (Real.exp_nonneg _), Real.mul_rpow hc0.le (Real.exp_nonneg _),
      ← Real.exp_mul, ← Real.exp_mul, norm_combo_sq]
    have h2 : c ^ (1 - θ) * c ^ θ = c := by
      rw [← Real.rpow_add hc0, sub_add_cancel, Real.rpow_one]
    calc _ = c ^ (1 - θ) * c ^ θ * (Real.exp (-‖x‖ ^ 2 / 2 * (1 - θ)) *
          Real.exp (-‖y‖ ^ 2 / 2 * θ) * Real.exp (θ * (1 - θ) * ‖x - y‖ ^ 2 / 2)) := by ring
      _ = _ := by
          rw [h2, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  have hPL := (TauCeti.hasPrekopaLeindler_volume E h0.le h1.le).lintegral h0.le h1.le
    (f := fun x => ρ x * F x) (g := fun x => ρ x * G x) (h := fun x => D * ρ x)
    (hρm.const_mul D).aemeasurable (fun x y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ h1'.le, ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← hid]
      calc _ = ρ x ^ (1 - θ) * ρ y ^ θ * (F x ^ (1 - θ) * G y ^ θ) := by ring
        _ ≤ ρ x ^ (1 - θ) * ρ y ^ θ *
            (D * ENNReal.ofReal (Real.exp (θ * (1 - θ) * ‖x - y‖ ^ 2 / 2))) :=
          mul_le_mul' le_rfl (h x y)
        _ = _ := by ring)
  rw [lintegral_const_mul _ hρm, hprob, mul_one] at hPL
  rwa [hγ, lintegral_withDensity_eq_lintegral_mul _ hρm hF,
    lintegral_withDensity_eq_lintegral_mul _ hρm hG]

section Sets

variable {A B : Set E}

/-- **Two sets at positive distance**, with a parameter. If all distances between points of the
measurable sets `A` and `B` are at least `t ≥ 0`, then
`γ B ^ (1 - θ) * γ A ^ θ ≤ exp (-θ (1 - θ) t² / 2)` for `0 < θ < 1`. -/
theorem stdGaussian_rpow_mul_le (hA : MeasurableSet A) (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a ∈ A, ∀ b ∈ B, t ≤ dist a b) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    (stdGaussian E).real B ^ (1 - θ) * (stdGaussian E).real A ^ θ ≤
      Real.exp (-(θ * (1 - θ) * t ^ 2 / 2)) := by
  have h1' : 0 < 1 - θ := by linarith
  have key := lintegral_rpow_mul_lintegral_rpow_stdGaussian_le h0 h1 (F := B.indicator 1)
    (G := A.indicator 1) (measurable_one.indicator hB) (measurable_one.indicator hA)
    (D := ENNReal.ofReal (Real.exp (-(θ * (1 - θ) * t ^ 2 / 2)))) (fun x y => by
      by_cases hx : x ∈ B
      · by_cases hy : y ∈ A
        · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Pi.one_apply,
            ENNReal.one_rpow, mul_one]
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ENNReal.one_le_ofReal,
            Real.one_le_exp_iff]
          have h2 : t ≤ ‖x - y‖ := by rw [← dist_eq_norm, dist_comm]; exact h y hy x hx
          have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h2 2) (mul_pos h0 h1').le
          linarith
        · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos h0]
      · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h1'])
  rw [lintegral_indicator_one hB, lintegral_indicator_one hA] at key
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top key
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h2

/-- **Two sets at positive distance.** If all distances between points of the measurable sets `A`
and `B` are at least `t ≥ 0`, then `γ A * γ B ≤ exp (-t² / 4)`. -/
theorem stdGaussian_mul_le (hA : MeasurableSet A) (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a ∈ A, ∀ b ∈ B, t ≤ dist a b) :
    (stdGaussian E).real A * (stdGaussian E).real B ≤ Real.exp (-t ^ 2 / 4) := by
  have h1 := stdGaussian_rpow_mul_le hA hB ht h (θ := 1 / 2) (by norm_num) (by norm_num)
  have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h12, ← Real.mul_rpow measureReal_nonneg measureReal_nonneg, ← Real.sqrt_eq_rpow,
    Real.sqrt_le_left (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm] at h1
  refine h1.trans (le_of_eq (congrArg _ ?_))
  push_cast
  ring

/-- The integral of `exp (d(x, A)² / 4)` with respect to the Gaussian measure is at most `1 / γ A`,
for every measurable set `A` with `γ A > 0`; the product is at most `1` for every measurable `A`. -/
theorem stdGaussian_mul_lintegral_exp_infDist_le (hA : MeasurableSet A) :
    stdGaussian E A * ∫⁻ x, ENNReal.ofReal (Real.exp (infDist x A ^ 2 / 4)) ∂stdGaussian E ≤ 1 := by
  have hm : Measurable fun x : E => ENNReal.ofReal (Real.exp (infDist x A ^ 2 / 4)) := by fun_prop
  have key := lintegral_rpow_mul_lintegral_rpow_stdGaussian_le (θ := 1 / 2) (by norm_num)
    (by norm_num) (F := A.indicator 1) (measurable_one.indicator hA) hm (D := 1) (fun x y => by
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, ENNReal.one_rpow, one_mul]
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h1 : infDist y A ≤ ‖x - y‖ := by
          rw [← dist_eq_norm, dist_comm]
          exact infDist_le_dist_of_mem hx
        have h2 := pow_le_pow_left₀ infDist_nonneg h1 2
        linarith
      · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
        exact zero_le)
  rw [lintegral_indicator_one hA, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at key
  rwa [← ENNReal.one_rpow (1 / 2), ENNReal.rpow_le_rpow_iff (by norm_num)] at key

/-- **Concentration of the Gaussian measure** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 14.2.2). The standard Gaussian measure of a Euclidean space has concentration with the bound
`2 exp (-t² / 4)`, in every dimension. -/
theorem hasConcentration_stdGaussian :
    HasConcentration (stdGaussian E) fun t => 2 * Real.exp (-t ^ 2 / 4) := by
  intro A B hA hB hA2 t ht h
  have h1 := stdGaussian_mul_le hA hB ht h
  nlinarith [mul_le_mul_of_nonneg_right hA2 (measureReal_nonneg (μ := stdGaussian E) (s := B))]

/-- **Exponents close to `1 / 2`.** If `γ A ≥ 1 / 2`, then for every `θ` with `0 < θ < 1` the points
at distance more than `t` from `A` have measure at most `2 ^ (θ / (1 - θ)) * exp (-θ t² / 2)`. The
isoperimetric inequality for the Gaussian measure gives the bound `exp (-t² / 2)`. -/
theorem stdGaussian_compl_cthickening_le (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (stdGaussian E).real A) {t : ℝ} (ht : 0 ≤ t) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    (stdGaussian E).real (cthickening t A)ᶜ ≤
      2 ^ (θ / (1 - θ)) * Real.exp (-θ * t ^ 2 / 2) := by
  have h1' : 0 < 1 - θ := by linarith
  have h2 := stdGaussian_rpow_mul_le hA isClosed_cthickening.measurableSet.compl ht
    (fun a ha b hb => by
      by_contra! hlt
      exact hb (mem_cthickening_of_dist_le b a t A ha (by rw [dist_comm]; exact hlt.le))) h0 h1
  have h3 := Real.rpow_le_rpow (by norm_num) hA2 h0.le
  have h4 : (stdGaussian E).real (cthickening t A)ᶜ ^ (1 - θ) ≤
      (2 ^ (θ / (1 - θ)) * Real.exp (-θ * t ^ 2 / 2)) ^ (1 - θ) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.rpow_mul two_pos.le,
      div_mul_cancel₀ _ h1'.ne', ← Real.exp_mul]
    have h5 := (mul_le_mul_of_nonneg_left h3
      (Real.rpow_nonneg (measureReal_nonneg (μ := stdGaussian E) (s := (cthickening t A)ᶜ))
        (1 - θ))).trans h2
    rw [one_div, Real.inv_rpow two_pos.le, mul_inv_le_iff₀ (by positivity)] at h5
    refine h5.trans (le_of_eq ?_)
    rw [mul_comm]
    congr 2
    ring
  exact (Real.rpow_le_rpow_iff measureReal_nonneg (by positivity) h1').1 h4

end Sets

section Functions

variable {f : E → ℝ} {K : ℝ≥0}

/-- The inequality for `F = exp (l f)` and `G = exp (-m f)`, where `m = (1 - θ) l / θ`. -/
private theorem lintegral_exp_mul_lintegral_exp_le (hf : LipschitzWith K f) (l : ℝ) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (l * f x)) ∂stdGaussian E) ^ (1 - θ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-((1 - θ) * l / θ) * f x)) ∂stdGaussian E) ^ θ ≤
        ENNReal.ofReal (Real.exp ((1 - θ) * (K ^ 2 * l ^ 2) / (2 * θ))) := by
  have h1' : 0 < 1 - θ := by linarith
  have hm := hf.continuous.measurable
  refine lintegral_rpow_mul_lintegral_rpow_stdGaussian_le h0 h1 (by fun_prop) (by fun_prop)
    fun x y => ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h2 : l * (f x - f y) ≤ |l| * (K * ‖x - y‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← Real.dist_eq, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (abs_nonneg _)
  have h3 : |l| * (K * ‖x - y‖) ≤ K ^ 2 * l ^ 2 / (2 * θ) + θ * ‖x - y‖ ^ 2 / 2 := by
    rw [← sq_abs l]
    have h4 : 0 ≤ (K * |l| - θ * ‖x - y‖) ^ 2 / (2 * θ) := by positivity
    have h5 : (K * |l| - θ * ‖x - y‖) ^ 2 / (2 * θ) = K ^ 2 * |l| ^ 2 / (2 * θ) +
        θ * ‖x - y‖ ^ 2 / 2 - |l| * (K * ‖x - y‖) := by
      field_simp
      ring
    linarith
  have h6 := mul_le_mul_of_nonneg_left (h2.trans h3) h1'.le
  have h7 : -((1 - θ) * l / θ) * f y * θ = -((1 - θ) * l * f y) := by field_simp
  have h8 : (1 - θ) * (K ^ 2 * l ^ 2 / (2 * θ)) = (1 - θ) * (K ^ 2 * l ^ 2) / (2 * θ) := by ring
  rw [h7]
  linarith

/-- The exponentials of a Lipschitz function are integrable for the Gaussian measure. -/
theorem integrable_exp_mul_stdGaussian (hf : LipschitzWith K f) (l : ℝ) :
    Integrable (fun x => Real.exp (l * f x)) (stdGaussian E) := by
  have hm := hf.continuous.measurable
  have h := lintegral_exp_mul_lintegral_exp_le (E := E) hf l (θ := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (Real.exp_pos _).le)]
  by_contra! h1
  rw [top_le_iff] at h1
  have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (-((1 - 1 / 2) * l / (1 / 2)) * f x)) ∂stdGaussian E
      ≠ 0 := by
    rw [Ne, lintegral_eq_zero_iff (by fun_prop)]
    intro h3
    obtain ⟨x, hx⟩ := h3.exists
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, not_le.2 (Real.exp_pos _)] at hx
  rw [h1, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul (by
    rw [Ne, ENNReal.rpow_eq_zero_iff_of_pos (by norm_num)]; exact h2)] at h
  exact absurd h (not_le.2 ENNReal.ofReal_lt_top)

/-- A Lipschitz function is integrable for the Gaussian measure. -/
theorem integrable_stdGaussian_of_lipschitzWith (hf : LipschitzWith K f) :
    Integrable f (stdGaussian E) := by
  refine Integrable.mono' ((integrable_exp_mul_stdGaussian hf 1).add
    (integrable_exp_mul_stdGaussian hf (-1))) hf.continuous.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le', Pi.add_apply]
  constructor <;>
  linarith [Real.add_one_le_exp (1 * f x), Real.add_one_le_exp (-1 * f x),
    Real.exp_pos (1 * f x), Real.exp_pos (-1 * f x)]

/-- **Concentration of Lipschitz functions for the Gaussian measure** (J. Matoušek, *Lectures on
Discrete Geometry*, Section 14.2). A function with the Lipschitz constant `K` is sub-Gaussian around
its mean with the constant `K²`, in every dimension. -/
theorem hasSubgaussianMGF_stdGaussian (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) (K ^ 2) (stdGaussian E) := by
  set m := ∫ y, f y ∂stdGaussian E with hmdef
  set g : E → ℝ := fun x => f x - m with hgdef
  have hg : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [hgdef] using hf.dist_le_mul x y
  have hgi : Integrable g (stdGaussian E) := integrable_stdGaussian_of_lipschitzWith hg
  have hg0 : ∫ x, g x ∂stdGaussian E = 0 := by
    rw [hgdef, integral_sub (integrable_stdGaussian_of_lipschitzWith hf) (integrable_const _)]
    simp [hmdef]
  refine ⟨fun l => integrable_exp_mul_stdGaussian hg l, fun l => ?_⟩
  have hint := integrable_exp_mul_stdGaussian (E := E) hg
  have h1 : ∀ u : ℝ, 1 ≤ ∫ x, Real.exp (u * g x) ∂stdGaussian E := fun u => by
    have h2 : ∫ x, (u * g x + 1) ∂stdGaussian E ≤ ∫ x, Real.exp (u * g x) ∂stdGaussian E :=
      integral_mono ((hgi.const_mul u).add (integrable_const _)) (hint u)
        fun x => Real.add_one_le_exp _
    rwa [integral_add (hgi.const_mul u) (integrable_const _), integral_const_mul, hg0, mul_zero,
      zero_add, integral_const, probReal_univ, one_smul] at h2
  have key : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      mgf g (stdGaussian E) l ≤ Real.exp (K ^ 2 * l ^ 2 / (2 * θ)) := by
    intro θ hθ
    have h1' : 0 < 1 - θ := by linarith [hθ.2]
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (lintegral_exp_mul_lintegral_exp_le hg l hθ.1 hθ.2)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall fun x => (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall fun x => (Real.exp_pos _).le),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h3
    have h4 : (1 : ℝ) ≤ (∫ x, Real.exp (-((1 - θ) * l / θ) * g x) ∂stdGaussian E) ^ θ :=
      Real.one_le_rpow (h1 _) hθ.1.le
    have h5 : mgf g (stdGaussian E) l ^ (1 - θ) ≤
        Real.exp (K ^ 2 * l ^ 2 / (2 * θ)) ^ (1 - θ) := by
      rw [← Real.exp_mul]
      refine (le_mul_of_one_le_right (Real.rpow_nonneg mgf_nonneg _) h4).trans (h3.trans ?_)
      exact Real.exp_le_exp.2 (le_of_eq (by ring))
    exact (Real.rpow_le_rpow_iff mgf_nonneg (Real.exp_nonneg _) h1').1 h5
  have hlim : Filter.Tendsto (fun θ : ℝ => Real.exp (K ^ 2 * l ^ 2 / (2 * θ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.exp (K ^ 2 * l ^ 2 / (2 * 1)))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div ?_ (by norm_num))
    exact Filter.tendsto_id.const_mul 2
  refine (ge_of_tendsto hlim ?_).trans (le_of_eq (by push_cast; ring_nf))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ using key θ hθ

/-- The upper tail: `f ≥ E f + t` with probability at most `exp (-t² / (2 K²))`. -/
theorem stdGaussian_integral_add_le (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | ∫ y, f y ∂stdGaussian E + t ≤ f x} ≤
      Real.exp (-t ^ 2 / (2 * K ^ 2)) := by
  have h := (hasSubgaussianMGF_stdGaussian hf).measure_ge_le ht
  push_cast at h
  refine le_of_eq_of_le (congrArg _ (Set.ext fun x => ?_)) h
  exact le_sub_iff_add_le'.symm

/-- Both tails: `|f - E f| ≥ t` with probability at most `2 exp (-t² / (2 K²))`. -/
theorem stdGaussian_le_abs_sub_integral (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t ≤ |f x - ∫ y, f y ∂stdGaussian E|} ≤
      2 * Real.exp (-t ^ 2 / (2 * K ^ 2)) := by
  have h := (hasSubgaussianMGF_stdGaussian hf).measure_ge_le ht
  have h' := (hasSubgaussianMGF_stdGaussian hf).neg.measure_ge_le ht
  push_cast at h h'
  have h1 : {x | t ≤ |f x - ∫ y, f y ∂stdGaussian E|} ⊆
      {x | t ≤ f x - ∫ y, f y ∂stdGaussian E} ∪
        {x | t ≤ (-fun x => f x - ∫ y, f y ∂stdGaussian E) x} := fun x hx =>
    le_abs.1 (show t ≤ |f x - ∫ y, f y ∂stdGaussian E| from hx)
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end Functions

end TopComb
