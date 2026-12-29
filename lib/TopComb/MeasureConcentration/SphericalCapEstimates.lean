module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TopComb.MeasureConcentration.SphericalCaps

/-!
# Upper and lower bounds for the measures of spherical caps

Let `P` be the uniform probability measure on the unit sphere of a Euclidean space of dimension
`n ≥ 3`, let `v` be a unit vector, and let `C(τ)` be the cap of the points `u` with `⟪v, u⟫ ≥ τ`.
The law of `⟪v, u⟫` has the density `(1 - s²) ^ ((n - 3) / 2) / B(1 / 2, (n - 1) / 2)`. The integral
of the density is compared with functions `g(τ) (1 - τ²) ^ ((n - 1) / 2)`, where `g` is a
combination of `1 / τ` and `1 / τ³`.

* `TopComb.uniformSphereMeasure_le_inner_eq`: the measure of `C(τ)` as an integral.
* `TopComb.uniformSphereMeasure_le_inner_mem_Ioo`: for `√(2 / n) ≤ τ < 1` the measure of `C(τ)` lies
  between `√(1 - τ²) ^ (n - 1) / (6 τ √n)` and `√(1 - τ²) ^ (n - 1) / (2 τ √n)`.
* `TopComb.uniformSphereMeasure_le_inner_mem_Icc`: for `0 ≤ τ ≤ √(2 / n)` it lies between `1 / 13`
  and `1 / 2`.
* `TopComb.uniformSphereMeasure_le_inner_lt_one_div_twelve`: in dimension `13` the lower bound
  `1 / 13` cannot be replaced by `1 / 12`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
-/

@[expose] public section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability

open scoped RealInnerProductSpace Topology

namespace TopComb

/-! ### The integral of the density -/

/-- The derivative of `g(s) (1 - s²) ^ a`. -/
private theorem hasDerivAt_mul_rpow {a s g' : ℝ} {g : ℝ → ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => -(g s * (1 - s ^ 2) ^ a))
      ((2 * a * s * g s - g' * (1 - s ^ 2)) * (1 - s ^ 2) ^ (a - 1)) s := by
  have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 1
  refine (hg.mul (h1.rpow_const (p := a) (.inl h0.ne'))).neg.congr_deriv ?_
  have h2 : (1 - s ^ 2) ^ a = (1 - s ^ 2) * (1 - s ^ 2) ^ (a - 1) := by
    rw [Real.rpow_sub_one h0.ne', mul_div_cancel₀ _ h0.ne']
  rw [h2]
  ring

private theorem continuous_density {a : ℝ} (ha : 1 ≤ a) :
    Continuous fun s : ℝ => (1 - s ^ 2) ^ (a - 1) :=
  (by fun_prop : Continuous fun s : ℝ => 1 - s ^ 2).rpow_const fun _ => .inr (by linarith)

private theorem continuousOn_mul_rpow {a τ : ℝ} (ha : 1 ≤ a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc τ 1)) :
    ContinuousOn (fun s => -(g s * (1 - s ^ 2) ^ a)) (Icc τ 1) :=
  (hg.mul ((by fun_prop : Continuous fun s : ℝ => 1 - s ^ 2).rpow_const
    fun _ => .inr (by linarith)).continuousOn).neg

/-- A lower bound for the integral of the density. -/
private theorem mul_rpow_le_integral {a τ : ℝ} (ha : 1 ≤ a) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc τ 1)) (hg' : ∀ s ∈ Ioo τ 1, HasDerivAt g (g' s) s)
    (h : ∀ s ∈ Ioo τ 1, 2 * a * s * g s - g' s * (1 - s ^ 2) ≤ 1) :
    g τ * (1 - τ ^ 2) ^ a ≤ ∫ s in τ..1, (1 - s ^ 2) ^ (a - 1) := by
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hτ1
    (continuousOn_mul_rpow ha hg)
    (fun s hs => (hasDerivAt_mul_rpow ⟨hτ.trans hs.1, hs.2⟩ (hg' s hs)).hasDerivWithinAt)
    (continuous_density ha).continuousOn.integrableOn_Icc fun s hs =>
      mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _) (h s hs)
  have h2 : (0 : ℝ) ^ a = 0 := Real.zero_rpow (by linarith)
  simpa [h2] using h1

/-- An upper bound for the integral of the density. -/
private theorem integral_le_mul_rpow {a τ : ℝ} (ha : 1 ≤ a) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∫ s in τ..1, (1 - s ^ 2) ^ (a - 1) ≤ 1 / (2 * a * τ) * (1 - τ ^ 2) ^ a := by
  have h1 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hτ1
    (continuousOn_mul_rpow ha (g := fun _ => 1 / (2 * a * τ)) continuousOn_const)
    (fun s hs => (hasDerivAt_mul_rpow ⟨hτ.trans hs.1, hs.2⟩
      (hasDerivAt_const s _)).hasDerivWithinAt)
    (continuous_density ha).continuousOn.integrableOn_Icc fun s hs =>
      le_mul_of_one_le_left (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _) (by
        rw [zero_mul, sub_zero, mul_one_div, one_le_div (by positivity)]
        nlinarith [hs.1])
  have h2 : (0 : ℝ) ^ a = 0 := Real.zero_rpow (by linarith)
  simpa [h2] using h1

/-- The lower bound with the function `g(s) = α / s - β / s³`. -/
private theorem sub_mul_rpow_le_integral {a τ α β : ℝ} (ha : 1 ≤ a) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h : ∀ y : ℝ, 0 < y → y * τ ^ 2 ≤ 1 →
      (2 * a - 1) * α + (α - (2 * a - 3) * β) * y - 3 * β * y ^ 2 ≤ 1) :
    (α / τ - β / τ ^ 3) * (1 - τ ^ 2) ^ a ≤ ∫ s in τ..1, (1 - s ^ 2) ^ (a - 1) := by
  refine mul_rpow_le_integral (g := fun s => α / s - β / s ^ 3)
    (g' := fun s => -α / s ^ 2 + 3 * β / s ^ 4) ha hτ hτ1 ?_ ?_ ?_
  · have h0 : ∀ s ∈ Icc τ 1, s ≠ 0 := fun s hs => (hτ.trans_le hs.1).ne'
    exact (continuousOn_const.div continuousOn_id h0).sub
      (continuousOn_const.div (continuousOn_id.pow 3) fun s hs => pow_ne_zero 3 (h0 s hs))
  · intro s hs
    have h0 : s ≠ 0 := (hτ.trans hs.1).ne'
    refine (((hasDerivAt_const s α).div (hasDerivAt_id s) h0).sub ((hasDerivAt_const s β).div
      (hasDerivAt_pow 3 s) (pow_ne_zero 3 h0))).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  · intro s hs
    have h0 : 0 < s := hτ.trans hs.1
    refine le_of_eq_of_le ?_ (h (s ^ 2)⁻¹ (by positivity) ?_)
    · field_simp
      ring
    · rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_left₀ hτ.le hs.1.le 2

/-! ### The normalizing constant -/

private theorem beta_half_eq (a : ℝ) :
    beta (1 / 2) a = √Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) := by
  rw [beta, Real.Gamma_one_half_eq, add_comm]

/-- Convexity of the logarithm of the Gamma function at the points `a`, `a + 1 / 2`, `a + 1`. -/
private theorem sq_Gamma_add_half_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ^ 2 ≤ a * Real.Gamma a ^ 2 := by
  have h0 := Real.Gamma_pos_of_pos ha
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma ha (by linarith : 0 < a + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show 1 / 2 * a + 1 / 2 * (a + 1) = a + 1 / 2 by ring, Real.Gamma_add_one ha.ne',
    ← Real.mul_rpow h0.le (by positivity), ← Real.sqrt_eq_rpow] at h
  calc Real.Gamma (a + 1 / 2) ^ 2 ≤ √(Real.Gamma a * (a * Real.Gamma a)) ^ 2 :=
        pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by linarith)).le h 2
    _ = a * Real.Gamma a ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring

private theorem pi_div_le_sq_beta {a : ℝ} (ha : 0 < a) : Real.pi / a ≤ beta (1 / 2) a ^ 2 := by
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2)
  rw [beta_half_eq, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
    div_le_div_iff₀ ha (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sq_Gamma_add_half_le ha).trans_eq (mul_comm _ _))
    Real.pi_pos.le

private theorem sq_beta_le_aux {a : ℝ} (ha : 0 < a) :
    beta (1 / 2) a ^ 2 ≤ Real.pi * (a + 1 / 2) / a ^ 2 := by
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2)
  have h2 := sq_Gamma_add_half_le (by linarith : 0 < a + 1 / 2)
  rw [show a + 1 / 2 + 1 / 2 = a + 1 by ring, Real.Gamma_add_one ha.ne', mul_pow] at h2
  rw [beta_half_eq, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]

private theorem beta_add_one {a : ℝ} (ha : 0 < a) :
    beta (1 / 2) (a + 1) = beta (1 / 2) a * (a / (a + 1 / 2)) := by
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2)
  rw [beta_half_eq, beta_half_eq, Real.Gamma_add_one ha.ne',
    show a + 1 + 1 / 2 = a + 1 / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  field_simp

/-- A sharp upper bound for the normalizing constant. -/
private theorem sq_beta_le {a : ℝ} (ha : 1 / 4 < a) :
    beta (1 / 2) a ^ 2 ≤ 4 * Real.pi / (4 * a - 1) := by
  -- the numbers `(4 a - 1) B(1 / 2, a)²` increase from `a` to `a + 1`
  have h1 : ∀ k : ℕ, (4 * a - 1) * beta (1 / 2) a ^ 2 ≤
      (4 * (a + k) - 1) * beta (1 / 2) (a + k) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      set b := a + k with hb
      have hb0 : 1 / 4 < b := by have := Nat.cast_nonneg (α := ℝ) k; linarith
      rw [Nat.cast_succ, ← add_assoc, ← hb, beta_add_one (by linarith), mul_pow, mul_left_comm,
        mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
  have h2 : ∀ k : ℕ, (4 * (a + k) - 1) * beta (1 / 2) (a + k) ^ 2 ≤
      Real.pi * (4 + 1 / (a + k)) := by
    intro k
    set b := a + k with hb
    have hb0 : 1 / 4 < b := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    refine (mul_le_mul_of_nonneg_left (sq_beta_le_aux (by linarith)) (by linarith)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h3 : Real.pi * (4 + 1 / b) * b ^ 2 = Real.pi * (4 * b ^ 2 + b) := by field_simp
    rw [h3]
    nlinarith [Real.pi_pos]
  have h3 : Tendsto (fun k : ℕ => Real.pi * (4 + 1 / (a + k))) atTop (𝓝 (Real.pi * (4 + 0))) :=
    ((tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ a
      tendsto_natCast_atTop_atTop)).const_add 4).const_mul _
  rw [le_div_iff₀ (by linarith), mul_comm]
  have h4 := ge_of_tendsto' h3 fun k => (h1 k).trans (h2 k)
  linarith

/-! ### The measure of a cap -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The measure of a cap as an integral.** For a unit vector `v` in a space of dimension `n ≥ 3`
and `0 ≤ τ ≤ 1` the cap `⟪v, u⟫ ≥ τ` has the measure
`(∫ s in τ..1, (1 - s²) ^ ((n - 3) / 2)) / B(1 / 2, (n - 1) / 2)`. -/
theorem uniformSphereMeasure_le_inner_eq (hn : 3 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (uniformSphereMeasure E).real {u | τ ≤ ⟪v, (u : E)⟫} =
      (∫ s in τ..1, (1 - s ^ 2) ^ (((finrank ℝ E : ℝ) - 1) / 2 - 1)) /
        beta (1 / 2) (((finrank ℝ E : ℝ) - 1) / 2) := by
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  set a := ((finrank ℝ E : ℝ) - 1) / 2 with ha
  have ha1 : 1 ≤ a := by linarith
  have hb : 0 < beta (1 / 2) a := beta_pos (by norm_num) (by linarith)
  have hm : Measurable fun u : sphere (0 : E) 1 => ⟪v, (u : E)⟫ := by fun_prop
  have h2 : (uniformSphereMeasure E).real {u | τ ≤ ⟪v, (u : E)⟫} =
      ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 => ⟪v, (u : E)⟫).real (Ici τ) := by
    rw [map_measureReal_apply hm measurableSet_Ici]
    rfl
  have h3 : Ioo (-1 : ℝ) 1 ∩ Ici τ = Ico τ 1 := by
    ext s
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
  rw [h2, map_inner_uniformSphereMeasure (by omega) v, hv]
  simp only [one_mul]
  rw [betaMeasure_map_centered_eq_withDensity, measureReal_def,
    withDensity_apply _ measurableSet_Ici, setLIntegral_indicator measurableSet_Ioo, h3,
    ← integral_eq_lintegral_of_nonneg_ae, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le h1, intervalIntegral.integral_div]
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact div_nonneg (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _) hb.le
  · exact ((continuous_density ha1).div_const _).aestronglyMeasurable

/-- The power in the bounds in terms of the exponent of the density. -/
private theorem sqrt_pow_eq_rpow {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    √x ^ (n - 1) = x ^ (((n : ℝ) - 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_sub hn]
  congr 1
  push_cast
  ring

/-- **The measure of a spherical cap** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.2). Let `v` be a unit vector in a space of dimension `n ≥ 3` and let
`√(2 / n) ≤ τ < 1`. The cap `⟪v, u⟫ ≥ τ` has measure between `√(1 - τ²) ^ (n - 1) / (6 τ √n)` and
`√(1 - τ²) ^ (n - 1) / (2 τ √n)`. -/
theorem uniformSphereMeasure_le_inner_mem_Ioo (hn : 3 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1) {τ : ℝ}
    (h0 : √(2 / finrank ℝ E) ≤ τ) (h1 : τ < 1) :
    (uniformSphereMeasure E).real {u | τ ≤ ⟪v, (u : E)⟫} ∈
      Ioo (1 / (6 * τ * √(finrank ℝ E)) * √(1 - τ ^ 2) ^ (finrank ℝ E - 1))
        (1 / (2 * τ * √(finrank ℝ E)) * √(1 - τ ^ 2) ^ (finrank ℝ E - 1)) := by
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hτ : 0 < τ := (Real.sqrt_pos.2 (by positivity)).trans_le h0
  have hs : 0 < 1 - τ ^ 2 := by nlinarith
  rw [uniformSphereMeasure_le_inner_eq hn hv hτ.le h1.le, sqrt_pow_eq_rpow (by omega) hs.le]
  have h2 : 2 / (finrank ℝ E : ℝ) ≤ τ ^ 2 := (Real.sqrt_le_left hτ.le).1 h0
  set n : ℝ := (finrank ℝ E : ℝ)
  set a := (n - 1) / 2 with ha
  have ha1 : 1 ≤ a := by linarith
  have hb : 0 < beta (1 / 2) a := beta_pos (by norm_num) (by linarith)
  have hR : 0 < (1 - τ ^ 2) ^ a := Real.rpow_pos_of_pos hs _
  have hn0 : 0 < √n := Real.sqrt_pos.2 (by linarith)
  have hsn : √n ^ 2 = n := Real.sq_sqrt (by linarith)
  constructor
  · have h3 := sub_mul_rpow_le_integral (α := 2 / (3 * n - 4)) (β := 0) ha1 hτ h1.le
      fun y hy hyτ => by
        have h4 : y ≤ n / 2 := by
          have h5 := (mul_le_mul_of_nonneg_left h2 hy.le).trans hyτ
          rw [mul_div_assoc', div_le_one (by linarith)] at h5
          linarith
        have h6 : 0 < 3 * n - 4 := by linarith
        rw [mul_zero, sub_zero, mul_zero, zero_mul, sub_zero, ← mul_comm y, ← add_mul,
          mul_div_assoc', div_le_one h6]
        linarith
    rw [zero_div, sub_zero] at h3
    rw [lt_div_iff₀ hb]
    refine lt_of_lt_of_le ?_ h3
    rw [mul_right_comm]
    refine mul_lt_mul_of_pos_right ?_ hR
    have h6 : 0 < 3 * n - 4 := by linarith
    have h7 : beta (1 / 2) a < 12 * √n / (3 * n - 4) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ((sq_beta_le (by linarith)).trans_lt ?_)
      rw [div_pow, mul_pow, hsn, div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith [Real.pi_lt_d2, mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn'),
        mul_lt_mul_of_pos_right Real.pi_lt_d2 (by positivity : 0 < (3 * n - 4) ^ 2)]
    rw [div_mul_eq_mul_div, one_mul, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [lt_div_iff₀ h6] at h7
    nlinarith [mul_lt_mul_of_pos_left h7 hτ]
  · rw [div_lt_iff₀ hb]
    refine (integral_le_mul_rpow ha1 hτ h1.le).trans_lt ?_
    rw [mul_right_comm (1 / (2 * τ * √n))]
    refine mul_lt_mul_of_pos_right ?_ hR
    have h7 : √n < a * beta (1 / 2) a := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      have h8 := mul_le_mul_of_nonneg_left (pi_div_le_sq_beta (by linarith : 0 < a)) (sq_nonneg a)
      rw [hsn, mul_pow]
      refine lt_of_lt_of_le ?_ h8
      rw [show a ^ 2 * (Real.pi / a) = Real.pi * a by field_simp]
      nlinarith [Real.pi_gt_d2]
    rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left h7 hτ]

/-- A lower bound for `(1 - 2 / n) ^ (n - 1)`. -/
private theorem le_one_sub_two_div_pow {n : ℕ} (hn : 6 ≤ n) :
    (1 - (2 / (3 * ((n : ℝ) - 1) ^ 2) + 2 / (((n : ℝ) - 1) ^ 2 * (((n : ℝ) - 1) ^ 2 - 1)))) *
      (100000 / 738906) ≤ (1 - 2 / (n : ℝ)) ^ (n - 1) := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (5 : ℝ) ≤ m := by push_cast at hn'; linarith
  rw [Nat.add_sub_cancel]
  push_cast
  rw [add_sub_cancel_right]
  set δ : ℝ := 2 / (3 * (m : ℝ) ^ 2) + 2 / ((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1)) with hδ
  have hm1 : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hx : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1 := Real.log_div_le_sum_range_add (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) m)) hx 2
  have h2 : (1 + (m : ℝ)⁻¹) / (1 - (m : ℝ)⁻¹) = (1 - 2 / ((m : ℝ) + 1))⁻¹ := by
    have h3 : (m : ℝ) ≠ 0 := by linarith
    have h4 : 1 - 2 / ((m : ℝ) + 1) = (m - 1) / (m + 1) := by field_simp; ring
    have h5 : 1 + (m : ℝ)⁻¹ = (m + 1) / m := by field_simp
    have h6 : 1 - (m : ℝ)⁻¹ = (m - 1) / m := by field_simp
    rw [h4, h5, h6, inv_div, div_div_div_cancel_right₀ h3]
  have h3 : 0 < 1 - 2 / ((m : ℝ) + 1) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  rw [h2, Real.log_inv] at h1
  have h4 : -2 - δ ≤ m * Real.log (1 - 2 / ((m : ℝ) + 1)) := by
    have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * m)
    have h6 : 2 * (m : ℝ) * (∑ i ∈ Finset.range 2, (m : ℝ)⁻¹ ^ (2 * i + 1) / (2 * i + 1) +
        (m : ℝ)⁻¹ ^ (2 * 2 + 1) / (1 - (m : ℝ)⁻¹ ^ 2)) = 2 + δ := by
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      rw [hδ, Finset.sum_range_succ, Finset.sum_range_one]
      have h7 : 1 - (m : ℝ)⁻¹ ^ 2 = ((m : ℝ) ^ 2 - 1) / m ^ 2 := by field_simp
      rw [h7]
      have h8 := hm1.ne'
      push_cast
      field_simp
      ring
    rw [h6] at h5
    linarith
  rw [← Real.exp_log h3, ← Real.exp_nat_mul]
  refine le_trans ?_ (Real.exp_le_exp.2 h4)
  have h8 : Real.exp 1 ^ 2 ≤ 7.38906 :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2).trans (by norm_num)
  have h9 : 100000 / 738906 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    refine le_trans (by norm_num) (inv_anti₀ (by positivity) h8)
  rw [show -2 - δ = -δ + -2 by ring, Real.exp_add]
  have h10 := Real.add_one_le_exp (-δ)
  rcases le_total 0 (1 - δ) with h | h
  · exact mul_le_mul (by linarith) h9 (by norm_num) (Real.exp_pos _).le
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by norm_num)).trans (by positivity)

/-- The numerical inequality behind the bound `1 / 13`. -/
private theorem numerical_bound {n : ℝ} (hn : 6 ≤ n) :
    4 * Real.pi / (2 * n - 3) ≤
      169 * (n / 2 * ((3 / 4 * n - 279 / 100) / ((n - 2) * (n - 31 / 10))) ^ 2) *
        ((1 - (2 / (3 * (n - 1) ^ 2) + 2 / ((n - 1) ^ 2 * ((n - 1) ^ 2 - 1)))) *
          (100000 / 738906)) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ n = x + 6 := ⟨n - 6, by linarith, by ring⟩
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_lt_d4.le
    (by norm_num)) (by linarith)).trans ?_
  rw [← sub_nonneg]
  have h1 : (x + 6 - 1) ^ 2 - 1 = (x + 4) * (x + 6) := by ring
  rw [h1, show x + 6 - 1 = x + 5 by ring, show x + 6 - 2 = x + 4 by ring,
    show x + 6 - 31 / 10 = x + 29 / 10 by ring, show 2 * (x + 6) - 3 = 2 * x + 9 by ring]
  have h2 : 0 ≤ (
      2799810474606/76969375 * x ^ 0 + 64579964304327/384846875 * x ^ 1 +
      386581760141586/1924234375 * x ^ 2 + 432290979902421/3848468750 * x ^ 3 +
      26523901990221/769693750 * x ^ 4 + 11630386511102/1924234375 * x ^ 5 +
      2243922593863/3848468750 * x ^ 6 + 20253123423/769693750 * x ^ 7 + 23006421/76969375 *
      x ^ 8) /
      ((x + 4) ^ 2 * (x + 29 / 10) ^ 2 * ((x + 5) ^ 2 * ((x + 4) * (x + 6))) * (2 * x + 9)) := by
    positivity
  refine h2.trans_eq ?_
  have h3 : x + 29 / 10 ≠ 0 := by positivity
  field_simp
  ring

private theorem aux1 {k q n : ℝ} (hk : k ≠ 0) (hq : q ≠ 0) :
    9 / 10 / k - 3 / 10 / (k * q) * n / 2 = (9 / 10 * q - 3 / 20 * n) / (k * q) := by
  field_simp
  ring

private theorem aux2 {k q y : ℝ} (hk : k ≠ 0) (hq : q ≠ 0) :
    1 - (k * (9 / 10 / k) + (9 / 10 / k - (k - 2) * (3 / 10 / (k * q))) * y -
        3 * (3 / 10 / (k * q)) * y ^ 2) =
      (1 / 10 * k * q - (9 / 10 * q - 3 / 10 * (k - 2)) * y + 9 / 10 * y ^ 2) / (k * q) := by
  field_simp
  ring

/-- The lower bound for the cap with `τ² = 2 / n`. -/
private theorem one_div_le_uniformSphereMeasure (hn : 3 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1) :
    1 / 13 ≤ (uniformSphereMeasure E).real {u | √(2 / finrank ℝ E) ≤ ⟪v, (u : E)⟫} := by
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  set τ := √(2 / (finrank ℝ E : ℝ)) with hτdef
  have hτ : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hτ2 : τ ^ 2 = 2 / (finrank ℝ E : ℝ) := Real.sq_sqrt (by positivity)
  have hτ1 : τ ≤ 1 := by
    refine (sq_le_one_iff₀ hτ.le).1 ?_
    rw [hτ2, div_le_one (by linarith)]
    linarith
  rw [uniformSphereMeasure_le_inner_eq hn hv hτ.le hτ1]
  set N := finrank ℝ E
  set n : ℝ := (N : ℝ) with hndef
  set a := (n - 1) / 2 with ha
  have ha1 : 1 ≤ a := by linarith
  have hb : 0 < beta (1 / 2) a := beta_pos (by norm_num) (by linarith)
  have hs : 0 ≤ 1 - τ ^ 2 := by nlinarith
  -- it suffices to find a function `g` with a good value at `τ`
  have key : ∀ α β : ℝ, 0 ≤ α - β * n / 2 → (∀ y : ℝ, 0 < y → y ≤ n / 2 →
      (n - 2) * α + (α - (n - 4) * β) * y - 3 * β * y ^ 2 ≤ 1) →
      4 * Real.pi / (2 * n - 3) ≤ 169 * (n / 2 * (α - β * n / 2) ^ 2) * (1 - 2 / n) ^ (N - 1) →
      1 / 13 ≤ (∫ s in τ..1, (1 - s ^ 2) ^ (a - 1)) / beta (1 / 2) a := by
    intro α β h0 hy h
    have h1 := sub_mul_rpow_le_integral (α := α) (β := β) ha1 hτ hτ1 fun y hy0 hyτ => by
      have h2 : y ≤ n / 2 := by
        rw [hτ2, mul_div_assoc', div_le_one (by linarith)] at hyτ
        linarith
      have h3 := hy y hy0 h2
      rw [ha]
      linarith
    have h2 : α / τ - β / τ ^ 3 = (α - β * n / 2) / τ := by
      have h3 : n * τ ^ 2 = 2 := by rw [hτ2]; field_simp
      field_simp
      linear_combination β * h3
    rw [h2, ← sqrt_pow_eq_rpow (by omega) hs] at h1
    rw [le_div_iff₀ hb]
    refine le_trans ?_ h1
    have h4 : beta (1 / 2) a ≤ 13 * ((α - β * n / 2) / τ * √(1 - τ ^ 2) ^ (N - 1)) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      refine (sq_beta_le (by linarith)).trans ?_
      rw [mul_pow, mul_pow, div_pow, ← pow_mul, mul_comm (N - 1), pow_mul, Real.sq_sqrt hs, hτ2]
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · rw [ha]
        ring_nf
      · field_simp
        ring
    linarith
  rcases le_or_gt 6 N with h6 | h6
  · have h6' : (6 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast h6
    have hk : 0 < n - 2 := by linarith
    have hq : 0 < n - 31 / 10 := by linarith
    have hg : 9 / 10 / (n - 2) - 3 / 10 / ((n - 2) * (n - 31 / 10)) * n / 2 =
        (3 / 4 * n - 279 / 100) / ((n - 2) * (n - 31 / 10)) := by
      rw [aux1 hk.ne' hq.ne']
      ring
    refine key (9 / 10 / (n - 2)) (3 / 10 / ((n - 2) * (n - 31 / 10))) ?_ (fun y hy hy' => ?_) ?_
    · rw [hg]
      exact div_nonneg (by linarith) (by positivity)
    · rw [← sub_nonneg]
      have h7 : 1 - ((n - 2) * (9 / 10 / (n - 2)) + (9 / 10 / (n - 2) -
          (n - 4) * (3 / 10 / ((n - 2) * (n - 31 / 10)))) * y -
            3 * (3 / 10 / ((n - 2) * (n - 31 / 10))) * y ^ 2) =
          (1 / 10 * (n - 2) * (n - 31 / 10) - (3 / 5 * (n - 2) - 39 / 100) * y +
            9 / 10 * y ^ 2) / ((n - 2) * (n - 31 / 10)) := by
        rw [show n - 4 = n - 2 - 2 by ring, aux2 hk.ne' hq.ne']
        ring
      rw [h7]
      refine div_nonneg ?_ (by positivity)
      nlinarith [sq_nonneg (y - (3 / 5 * (n - 2) - 39 / 100) * (5 / 9))]
    · rw [hg]
      exact (numerical_bound h6').trans (mul_le_mul_of_nonneg_left (le_one_sub_two_div_pow h6)
        (by positivity))
  · have h8 : ∀ y : ℝ, 0 < y → y ≤ n / 2 → (n - 2) * (2 / (3 * n - 4)) +
        (2 / (3 * n - 4) - (n - 4) * 0) * y - 3 * 0 * y ^ 2 ≤ 1 := by
      intro y hy hy'
      have h9 : 0 < 3 * n - 4 := by linarith
      rw [mul_zero, sub_zero, mul_zero, zero_mul, sub_zero, ← mul_comm y, ← add_mul,
        mul_div_assoc', div_le_one h9]
      linarith
    refine key (2 / (3 * n - 4)) 0 ?_ h8 ?_
    · rw [zero_mul, zero_div, sub_zero]
      exact div_nonneg (by norm_num) (by linarith)
    · have h9 := Real.pi_lt_d4
      interval_cases N <;> norm_num [hndef] <;> linarith

/-- **The measure of a large spherical cap** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.2). Let `v` be a unit vector in a space of dimension `n ≥ 3` and let
`0 ≤ τ ≤ √(2 / n)`. The cap `⟪v, u⟫ ≥ τ` has measure between `1 / 13` and `1 / 2`. -/
theorem uniformSphereMeasure_le_inner_mem_Icc (hn : 3 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ √(2 / finrank ℝ E)) :
    (uniformSphereMeasure E).real {u | τ ≤ ⟪v, (u : E)⟫} ∈ Icc (1 / 13 : ℝ) (1 / 2) := by
  refine ⟨(one_div_le_uniformSphereMeasure hn hv).trans (measureReal_mono fun u hu => h1.trans hu),
    (measureReal_mono fun u hu => h0.trans hu).trans
      ((uniformSphereMeasure_le_inner hv le_rfl zero_le_one).trans (by simp))⟩

/-- **The bound `1 / 12` does not hold in every dimension.** In dimension `13` the cap
`⟪v, u⟫ ≥ √(2 / 13)` has measure less than `1 / 12`. -/
theorem uniformSphereMeasure_le_inner_lt_one_div_twelve (hn : finrank ℝ E = 13) {v : E}
    (hv : ‖v‖ = 1) :
    (uniformSphereMeasure E).real {u | √(2 / 13) ≤ ⟪v, (u : E)⟫} < 1 / 12 := by
  set τ := √(2 / 13 : ℝ) with hτdef
  have hτ : 0 < τ := Real.sqrt_pos.2 (by norm_num)
  have hτ2 : τ ^ 2 = 2 / 13 := Real.sq_sqrt (by norm_num)
  have hτ1 : τ ≤ 1 := (sq_le_one_iff₀ hτ.le).1 (by rw [hτ2]; norm_num)
  have hint : ∀ x : ℝ, ∫ s in x..1, (1 - s ^ 2) ^ (((13 : ℕ) - 1 : ℝ) / 2 - 1) = 256 / 693 -
      (x - 5 / 3 * x ^ 3 + 2 * x ^ 5 - 10 / 7 * x ^ 7 + 5 / 9 * x ^ 9 - x ^ 11 / 11) := by
    intro x
    have h1 : ∀ s ∈ uIcc x 1, HasDerivAt (fun s : ℝ => s - 5 / 3 * s ^ 3 + 2 * s ^ 5 -
        10 / 7 * s ^ 7 + 5 / 9 * s ^ 9 - s ^ 11 / 11)
          ((1 - s ^ 2) ^ (((13 : ℕ) - 1 : ℝ) / 2 - 1)) s := by
      intro s _
      rw [show (((13 : ℕ) - 1 : ℝ) / 2 - 1) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      refine ((((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).const_mul (5 / 3))).add
        ((hasDerivAt_pow 5 s).const_mul 2)).sub ((hasDerivAt_pow 7 s).const_mul (10 / 7))).add
          ((hasDerivAt_pow 9 s).const_mul (5 / 9))).sub
            ((hasDerivAt_pow 11 s).div_const 11)).congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((continuous_density (by norm_num)).intervalIntegrable _ _)]
    norm_num
  have h0 := uniformSphereMeasure_le_inner (E := E) hv le_rfl zero_le_one
  rw [uniformSphereMeasure_le_inner_eq (by omega) hv le_rfl zero_le_one, hn, hint] at h0
  rw [uniformSphereMeasure_le_inner_eq (by omega) hv hτ.le hτ1, hn, hint]
  have hb : 0 < beta (1 / 2) (((13 : ℕ) - 1 : ℝ) / 2) := beta_pos (by norm_num) (by norm_num)
  rw [div_le_iff₀ hb] at h0
  norm_num at h0
  rw [div_lt_iff₀ hb]
  have h3 : τ - 5 / 3 * τ ^ 3 + 2 * τ ^ 5 - 10 / 7 * τ ^ 7 + 5 / 9 * τ ^ 9 - τ ^ 11 / 11 =
      τ * (1 - 5 / 3 * (2 / 13) + 2 * (2 / 13) ^ 2 - 10 / 7 * (2 / 13) ^ 3 +
        5 / 9 * (2 / 13) ^ 4 - (2 / 13) ^ 5 / 11) := by
    rw [← hτ2]
    ring
  have h4 : (39223 : ℝ) / 100000 < τ := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [h3]
  norm_num at h0 ⊢
  linarith

end TopComb
