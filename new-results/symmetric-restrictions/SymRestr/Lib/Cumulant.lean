module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The logarithm of the characteristic function of a small random variable

* `SymRestr.cumulant_estimate`: the estimate (5.1) of the manuscript,
  `|log E e^{iY} + ½ E Y²| ≤ η E Y²` for a random variable with `E Y = 0` and `|Y| ≤ η ≤ ½`;
* `SymRestr.cumulant_estimate_sum`: the same for a finite distribution;
* `SymRestr.exists_prod_char_eq_exp`: the characteristic function of a sum of independent centered
  variables with finitely many values as `exp(-V/2 + R)`, where `V` is the variance and
  `|R| ≤ η V`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex

namespace SymRestr

/-- The remainder of the expansion of `e^{iy}` of second order. -/
theorem norm_exp_I_sub_le {y : ℝ} (hy : |y| ≤ 1) :
    ‖exp (I * y) - (1 + I * y - y ^ 2 / 2)‖ ≤ |y| ^ 3 / 3 := by
  have h := Complex.exp_bound' (x := I * y) (n := 3) (by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    norm_num
    linarith)
  rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · congr 2
    have := I_sq
    push_cast
    linear_combination (-(y : ℂ) ^ 2 / 2) * this
  · push_cast
    ring

/-- The last step of the estimate (5.1): if `w = -V/2 + R` with `|R| ≤ ηV/3` and `V ≤ η² ≤ ¼`, then
`|log(1 + w) + V/2| ≤ ηV`. -/
theorem norm_log_add_half_le {η V : ℝ} {z : ℂ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) (hV : 0 ≤ V)
    (hV' : V ≤ η ^ 2) (hz : ‖z - (1 - V / 2)‖ ≤ η * V / 3) :
    ‖log z + V / 2‖ ≤ η * V := by
  set w : ℂ := z - 1 with hw
  have hz' : z = 1 + w := by rw [hw]; ring
  have h1 : ‖w + V / 2‖ ≤ η * V / 3 := by
    refine (le_of_eq ?_).trans hz
    rw [hw]
    congr 1
    ring
  have hV2 : ‖(V / 2 : ℂ)‖ = V / 2 := by
    rw [show (V / 2 : ℂ) = ((V / 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hηV : η * V ≤ V / 2 := by nlinarith
  have h2 : ‖w‖ ≤ 2 / 3 * V := by
    calc ‖w‖ = ‖(w + V / 2) - V / 2‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖w + V / 2‖ + ‖(V / 2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 / 3 * V := by rw [hV2]; linarith
  have hV4 : V ≤ 1 / 4 := by nlinarith
  have h3 : ‖w‖ ≤ 1 / 6 := by linarith
  have h4 := norm_log_one_add_sub_self_le (z := w) (by linarith)
  have h5 : (1 - ‖w‖)⁻¹ ≤ 6 / 5 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h6 : ‖w‖ ^ 2 ≤ 4 / 9 * (V * (η / 2)) := by
    have : V ≤ η / 2 := by nlinarith
    calc ‖w‖ ^ 2 ≤ (2 / 3 * V) ^ 2 := by gcongr
      _ = 4 / 9 * (V * V) := by ring
      _ ≤ _ := by gcongr
  have h7 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ 4 / 9 * (V * (η / 2)) * (6 / 5) / 2 := by
    have : 0 ≤ (1 - ‖w‖)⁻¹ := inv_nonneg.2 (by linarith)
    gcongr
  calc ‖log z + V / 2‖ = ‖(log (1 + w) - w) + (w + V / 2)‖ := by rw [hz']; congr 1; ring
    _ ≤ ‖log (1 + w) - w‖ + ‖w + V / 2‖ := norm_add_le _ _
    _ ≤ η * V := by nlinarith [mul_nonneg hη hV]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The estimate (5.1).** Let `Y` be a real random variable with `E Y = 0` and `|Y| ≤ η ≤ ½`.
Then `|log E e^{iY} + ½ E Y²| ≤ η E Y²`. -/
theorem cumulant_estimate {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y μ) {η : ℝ} (hη : η ≤ 1 / 2) (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ η)
    (h0 : ∫ ω, Y ω ∂μ = 0) :
    ‖log (∫ ω, exp (I * Y ω) ∂μ) + 1 / 2 * ∫ ω, Y ω ^ 2 ∂μ‖ ≤ η * ∫ ω, Y ω ^ 2 ∂μ := by
  have hη0 : 0 ≤ η := by
    obtain ⟨ω, hω⟩ := hb.exists
    exact (abs_nonneg _).trans hω
  have hi : Integrable Y μ := .of_bound hY η hb
  have hb2 : ∀ᵐ ω ∂μ, Y ω ^ 2 ≤ η ^ 2 := hb.mono fun ω h => by
    rw [← sq_abs]
    gcongr
  have hi2 : Integrable (fun ω => Y ω ^ 2) μ := .of_bound (hY.pow 2) (η ^ 2) (hb2.mono fun ω h => by
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  have hie : Integrable (fun ω => exp (I * Y ω)) μ := by
    refine .of_bound ?_ 1 (.of_forall fun ω => (norm_exp_I_mul_ofReal _).le)
    exact (by fun_prop : Continuous fun y : ℝ => exp (I * y)).comp_aestronglyMeasurable hY
  set V := ∫ ω, Y ω ^ 2 ∂μ with hV
  have hV0 : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hV1 : V ≤ η ^ 2 := by
    refine (integral_mono_ae hi2 (integrable_const _) hb2).trans (le_of_eq ?_)
    simp
  have hi1 : Integrable (fun ω => (1 + I * Y ω - Y ω ^ 2 / 2 : ℂ)) μ := by
    have := hi2.ofReal (𝕜 := ℂ)
    push_cast at this
    exact ((integrable_const _).add (hi.ofReal.const_mul I)).sub (this.div_const 2)
  have h1 : ∫ ω, (1 + I * Y ω - Y ω ^ 2 / 2 : ℂ) ∂μ = 1 - V / 2 := by
    have h2 : Integrable (fun ω => (Y ω ^ 2 : ℂ)) μ := by
      have := hi2.ofReal (𝕜 := ℂ)
      push_cast at this
      exact this
    have h3 : ∫ ω, (Y ω : ℂ) ^ 2 ∂μ = V := by
      rw [hV, ← integral_complex_ofReal]
      push_cast
      rfl
    have h4 : ∫ ω, (1 + I * Y ω : ℂ) ∂μ = 1 := by
      refine (integral_add (integrable_const _) (hi.ofReal.const_mul I)).trans ?_
      rw [integral_const_mul, integral_ofReal, h0]
      simp
    refine (integral_sub ((integrable_const _).add (hi.ofReal.const_mul I))
      (h2.div_const 2)).trans ?_
    exact congrArg₂ (· - ·) h4 ((integral_div _ _).trans (congrArg (· / 2) h3))
  have h2 : ‖(∫ ω, exp (I * Y ω) ∂μ) - (1 - V / 2)‖ ≤ η * V / 3 := by
    rw [← h1, ← integral_sub hie hi1]
    refine (norm_integral_le_of_norm_le (g := fun ω => η / 3 * Y ω ^ 2) (hi2.const_mul _)
      (hb.mono fun ω h => (norm_exp_I_sub_le (h.trans (by linarith))).trans ?_)).trans
      (le_of_eq ?_)
    · rw [pow_succ, sq_abs]
      nlinarith [sq_nonneg (Y ω)]
    · rw [integral_const_mul, ← hV]
      ring
  have h3 := norm_log_add_half_le hη0 hη hV0 hV1 h2
  rwa [one_div, inv_mul_eq_div]

/-- The estimate (5.1) for a finite distribution: `Y` has the value `y j` with probability `p j`. -/
theorem cumulant_estimate_sum {κ : Type*} [Fintype κ] {p y : κ → ℝ} {η : ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) (hη : η ≤ 1 / 2) (hb : ∀ j, |y j| ≤ η) (h0 : ∑ j, p j * y j = 0) :
    ‖log (∑ j, p j * exp (I * y j)) + 1 / 2 * ∑ j, p j * y j ^ 2‖ ≤ η * ∑ j, p j * y j ^ 2 := by
  let _ : MeasurableSpace κ := ⊤
  let μ : Measure κ := ∑ j, ENNReal.ofReal (p j) • Measure.dirac j
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hp j, hp1, ENNReal.ofReal_one]⟩
  have hint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : κ → E) :
      ∫ j, f j ∂μ = ∑ j, p j • f j := by
    have (j : κ) : IsFiniteMeasure (ENNReal.ofReal (p j) • Measure.dirac j) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure fun j _ => .of_finite]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp j)]
  have h := cumulant_estimate (μ := μ) (Y := y) (measurable_of_finite y).aestronglyMeasurable hη
    (.of_forall hb) (by rw [hint]; exact h0)
  rw [hint, hint] at h
  simp only [smul_eq_mul, real_smul] at h
  exact_mod_cast h

/-- **Characteristic functions near zero.** For `l ∈ t` let `Y_l` be a centered variable with the
values `y l j`, `|y l j| ≤ η ≤ ½`, and the probabilities `p l j`, and let `V` be the sum of the
variances of `n l` copies of `Y_l`. Then `∏ (E e^{iY_l})^{n l} = exp(-V/2 + R)` with `|R| ≤ ηV`. -/
theorem exists_prod_char_eq_exp {ι κ : Type*} [Fintype κ] (t : Finset ι) (n : ι → ℕ)
    {p y : ι → κ → ℝ} {η : ℝ} (hp : ∀ l ∈ t, ∀ j, 0 ≤ p l j) (hp1 : ∀ l ∈ t, ∑ j, p l j = 1)
    (hη : η ≤ 1 / 2) (hb : ∀ l ∈ t, ∀ j, |y l j| ≤ η)
    (h0 : ∀ l ∈ t, ∑ j, p l j * y l j = 0) :
    ∃ R : ℂ, ‖R‖ ≤ η * ∑ l ∈ t, n l * ∑ j, p l j * y l j ^ 2 ∧
      ∏ l ∈ t, (∑ j, p l j * exp (I * y l j)) ^ n l =
        exp (-(∑ l ∈ t, n l * ∑ j, p l j * y l j ^ 2 : ℝ) / 2 + R) := by
  classical
  let V (l : ι) : ℝ := ∑ j, p l j * y l j ^ 2
  let F (l : ι) : ℂ := ∑ j, p l j * exp (I * y l j)
  have hest (l : ι) (hl : l ∈ t) := cumulant_estimate_sum (hp l hl) (hp1 l hl) hη (hb l hl)
    (h0 l hl)
  have hF (l : ι) (hl : l ∈ t) : F l ≠ 0 := by
    intro h
    -- the real part of `F l` is positive
    have h1 : (F l).re = ∑ j, p l j * Real.cos (y l j) := by
      simp only [F, re_sum, re_ofReal_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm I, exp_ofReal_mul_I_re]
    have h2 : ∑ j, p l j * (1 / 2) ≤ ∑ j, p l j * Real.cos (y l j) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp l hl j)
      have h3 := Real.one_sub_sq_div_two_le_cos (x := y l j)
      have h4 := hb l hl j
      have h5 := sq_abs (y l j)
      nlinarith [abs_nonneg (y l j)]
    rw [← Finset.sum_mul, hp1 l hl, ← h1, h] at h2
    norm_num at h2
  refine ⟨∑ l ∈ t, n l * (log (F l) + 1 / 2 * V l), ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [norm_mul, norm_natCast]
    refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans (le_of_eq
      (mul_left_comm (n l : ℝ) η (V l)))
    have := hest l hl
    push_cast [V] at this ⊢
    exact this
  · have h1 : (-(∑ l ∈ t, n l * V l : ℝ) / 2 + ∑ l ∈ t, n l * (log (F l) + 1 / 2 * V l) : ℂ) =
        ∑ l ∈ t, n l * log (F l) := by
      push_cast
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    change ∏ l ∈ t, F l ^ n l = exp (-(∑ l ∈ t, n l * V l : ℝ) / 2 + _)
    rw [h1, exp_sum]
    exact Finset.prod_congr rfl fun l hl => by rw [exp_nat_mul, exp_log (hF l hl)]

end SymRestr
