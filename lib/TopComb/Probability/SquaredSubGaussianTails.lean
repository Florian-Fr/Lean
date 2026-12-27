module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Moments.SubExponential
import TauCeti.Probability.Moments.SubGaussian

/-!
# Sums of squares of sub-Gaussian variables with matching variance

Let `X` be a random variable with `E exp (t X) ≤ exp (t² / 2)` for all `t`, and suppose that
`E X² = 1`, the largest value that this condition allows. Examples are standard normal variables and
normalized sums `∑ u_j s_j` of independent signs. For such variables the fourth moment is at most
`3`, and a sum of the squares of `k` independent ones is concentrated around `k` with the same
leading constant as the chi-squared law: for `0 ≤ δ ≤ 1` both tails at `(1 ± δ) k` are at most
`exp (-k (δ² / 4 - 3 δ³ / 16))`.

## Main results

* `integral_pow_four_le_three`: the fourth moment is at most `3`.
* `measureReal_sum_sq_ge_le`, `measureReal_sum_sq_le_le`: the two tails of `∑ X_i²`.
* `measureReal_sum_sq_notMem_Icc_le`: both tails together.

## References

* D. Achlioptas, *Database-friendly random projections*, Proc. PODS 2001, 274–281.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.2.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TopComb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Elementary inequalities -/

private theorem quartic_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 + x ^ 4 / 24 ≤ cosh x := by
  have h := sum_le_hasSum (Finset.range 3) (fun n _ => by
    rw [pow_mul]; positivity) (Real.hasSum_cosh x)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem log_one_add_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  rw [log_le_iff_le_exp (by linarith)]
  set y := x - x ^ 2 / 2 + x ^ 3 / 3 with hy
  have hy' : y = x * (1 - x / 2 + x ^ 2 / 3) := by rw [hy]; ring
  have hy0 : 0 ≤ y := by
    rw [hy']
    exact mul_nonneg h0 (by nlinarith)
  have h2 := sum_le_exp_of_nonneg hy0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  refine le_trans ?_ h2
  -- the cube is bounded from below by the first two terms
  have h3 : x ^ 3 * (1 - 3 * x / 2) ≤ y ^ 3 := by
    rw [hy', mul_pow]
    have h4 : 1 - 3 * x / 2 ≤ (1 - x / 2 + x ^ 2 / 3) ^ 3 := by
      have h5 : 0 ≤ 1 - x / 2 := by linarith
      have h6 : (1 - x / 2) ^ 3 ≤ (1 - x / 2 + x ^ 2 / 3) ^ 3 := by gcongr; nlinarith
      nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 6 - x)]
    gcongr
  have h7 : 0 ≤ x ^ 4 * (1 / 24 + (1 - x) / 6 + x ^ 2 / 18) := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  have h8 : y ^ 2 / 2 = (x ^ 2 - x ^ 3 + 11 / 12 * x ^ 4 - x ^ 5 / 3 + x ^ 6 / 9) / 2 := by
    rw [hy]; ring
  rw [h8]
  nlinarith

private theorem quadratic_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    1 - t + 3 / 2 * t ^ 2 ≤ exp (-t + t ^ 2 + 3 / 2 * t ^ 3) := by
  set a := t - 3 / 2 * t ^ 2 with ha
  have ha0 : 0 ≤ a := by nlinarith
  have ha1 : a < 1 := by nlinarith
  have h := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity)
    (hasSum_pow_div_log_of_abs_lt_one (x := a) (by rwa [abs_of_nonneg ha0]))
  norm_num [Finset.sum_range_succ] at h
  rw [show 1 - t + 3 / 2 * t ^ 2 = 1 - a by rw [ha]; ring, ← log_le_iff_le_exp (by linarith)]
  have : a ^ 2 / 2 = t ^ 2 / 2 - 3 / 2 * t ^ 3 + 9 / 8 * t ^ 4 := by rw [ha]; ring
  nlinarith [pow_nonneg h0 4]

private theorem exp_neg_le {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos y)]
  calc 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by nlinarith [pow_nonneg hy 4]
    _ ≤ _ := by
      gcongr
      · nlinarith
      · exact quadratic_le_exp_of_nonneg hy

private theorem integral_combination [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Integrable f P)
    (hg : Integrable g P) (a b c : ℝ) :
    ∫ ω, (a + b * f ω + c * g ω) ∂P = a + b * ∫ ω, f ω ∂P + c * ∫ ω, g ω ∂P := by
  have h1 : Integrable (fun ω => a + b * f ω) P := (integrable_const a).add (hf.const_mul b)
  rw [integral_add h1 (hg.const_mul c), integral_add (integrable_const a) (hf.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

/-! ### One variable -/

/-- A variable with `E exp (t X) ≤ exp (t² / 2)` for all `t` and `E X² = 1` has `E X⁴ ≤ 3`: compare
the terms of order `t⁴` in `E cosh (t X) ≤ exp (t² / 2)`. -/
theorem integral_pow_four_le_three {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 P)
    (h2 : ∫ ω, X ω ^ 2 ∂P = 1) [IsProbabilityMeasure P] : ∫ ω, X ω ^ 4 ∂P ≤ 3 := by
  have hi2 : Integrable (fun ω => X ω ^ 2) P := (hX.memLp 2).integrable_sq
  have hi4 : Integrable (fun ω => X ω ^ 4) P := by
    refine (hX.memLp 4).integrable_norm_pow (p := 4) (by norm_num) |>.congr ?_
    exact .of_forall fun ω => by simp [Even.pow_abs (by decide : Even 4)]
  -- the estimate for a fixed parameter
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → ∫ ω, X ω ^ 4 ∂P ≤ 3 + 3 * t ^ 2 := by
    intro t ht0 ht1
    have h1 : ∫ ω, cosh (t * X ω) ∂P ≤ exp (t ^ 2 / 2) := by
      have h3 := hX.mgf_le t
      have h4 := hX.mgf_le (-t)
      simp only [mgf, NNReal.coe_one, one_mul, neg_sq] at h3 h4
      have h5 : ∀ ω, cosh (t * X ω) = (exp (t * X ω) + exp (-t * X ω)) / 2 := fun ω => by
        rw [cosh_eq, neg_mul]
      simp only [h5]
      rw [integral_div, integral_add (hX.integrable_exp_mul t) (hX.integrable_exp_mul (-t))]
      linarith
    have hic : Integrable (fun ω => cosh (t * X ω)) P := by
      refine (((hX.integrable_exp_mul t).add (hX.integrable_exp_mul (-t))).div_const 2).congr ?_
      exact .of_forall fun ω => by simp [cosh_eq]
    have h6 : ∫ ω, (1 + t ^ 2 / 2 * X ω ^ 2 + t ^ 4 / 24 * X ω ^ 4) ∂P ≤
        ∫ ω, cosh (t * X ω) ∂P := by
      refine integral_mono (((integrable_const _).add (hi2.const_mul _)).add (hi4.const_mul _))
        hic fun ω => ?_
      refine le_trans (le_of_eq ?_) (quartic_le_cosh _)
      ring
    rw [integral_combination hi2 hi4, h2] at h6
    have h7 := exp_bound' (x := t ^ 2 / 2) (by positivity) (by nlinarith) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h7
    have h8 : t ^ 4 / 24 * ∫ ω, X ω ^ 4 ∂P ≤ t ^ 4 / 24 * (3 + 3 * t ^ 2) := by
      nlinarith [pow_pos ht0 6]
    exact le_of_mul_le_mul_left h8 (by positivity)
  have hlim : Filter.Tendsto (fun t : ℝ => 3 + 3 * t ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (3 + 3 * 0 ^ 2)) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_pow two_ne_zero, mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using key t ht.1 ht.2.le

/-! ### Sums of squares -/

section Sum

variable {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}

/-- **Upper tail.** Let `X_i` be `k` independent variables with `E exp (t X_i) ≤ exp (t² / 2)`. For
`0 ≤ δ ≤ 1` one has `∑ X_i² ≥ (1 + δ) k` with probability at most `exp (-k (δ² / 4 - δ³ / 6))`. -/
theorem measureReal_sum_sq_ge_le (hind : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) 1 P)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * Fintype.card ι ≤ ∑ i, X i ω ^ 2} ≤
      exp (-(Fintype.card ι * (δ ^ 2 / 4 - δ ^ 3 / 6))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hδ : 0 < 1 + δ := by linarith
  set t := δ / (2 * (1 + δ)) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 1 - 2 * t = (1 + δ)⁻¹ := by rw [ht]; field_simp; ring
  have ht2 : 2 * ((1 : NNReal) : ℝ) * t < 1 := by
    have : 0 < (1 + δ)⁻¹ := by positivity
    rw [NNReal.coe_one, mul_one]
    linarith
  have hind' : iIndepFun (fun i ω => X i ω ^ 2) P :=
    hind.comp (fun _ x => x ^ 2) fun _ => by fun_prop
  have hm : ∀ i, AEMeasurable (fun ω => X i ω ^ 2) P := fun i => (hX i).aemeasurable.pow_const 2
  have hint : Integrable (fun ω => exp (t * ∑ i, X i ω ^ 2)) P :=
    hind'.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ) (fun i _ => hm i)
      fun i _ => (hX i).integrable_exp_mul_sq ht2
  refine (measure_ge_le_exp_mul_mgf _ ht0 hint).trans ?_
  have hsum : mgf (fun ω => ∑ i, X i ω ^ 2) P t ≤ exp (Fintype.card ι * (log (1 + δ) / 2)) := by
    have h2 := hind'.mgf_sum₀ hm (t := t) Finset.univ
    rw [show (∑ i, fun ω => X i ω ^ 2) = fun ω => ∑ i, X i ω ^ 2 by ext; simp] at h2
    rw [h2, ← nsmul_eq_mul, exp_nsmul, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i _ => ?_
    refine ((hX i).integral_exp_mul_sq_le ht0 ht2).trans (le_of_eq ?_)
    rw [NNReal.coe_one, mul_one, ht1, rpow_def_of_pos (by positivity), log_inv]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left hsum (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have h3 : t * ((1 + δ) * Fintype.card ι) = Fintype.card ι * (δ / 2) := by
    rw [ht]; field_simp
  rw [neg_mul, h3]
  have h4 := mul_le_mul_of_nonneg_left (log_one_add_le h0 h1)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  linarith

/-- **Lower tail.** Let `X_i` be `k` independent variables with `E exp (t X_i) ≤ exp (t² / 2)` and
`E X_i² = 1`. For `0 ≤ δ ≤ 1` one has `∑ X_i² ≤ (1 - δ) k` with probability at most
`exp (-k (δ² / 4 - 3 δ³ / 16))`. -/
theorem measureReal_sum_sq_le_le (hind : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) 1 P)
    (hX2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    P.real {ω | ∑ i, X i ω ^ 2 ≤ (1 - δ) * Fintype.card ι} ≤
      exp (-(Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set t := δ / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : 2 * ((1 : NNReal) : ℝ) * (-t) < 1 := by
    rw [NNReal.coe_one, mul_one]
    linarith
  have hind' : iIndepFun (fun i ω => X i ω ^ 2) P :=
    hind.comp (fun _ x => x ^ 2) fun _ => by fun_prop
  have hm : ∀ i, AEMeasurable (fun ω => X i ω ^ 2) P := fun i => (hX i).aemeasurable.pow_const 2
  have hint : Integrable (fun ω => exp (-t * ∑ i, X i ω ^ 2)) P :=
    hind'.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ) (fun i _ => hm i)
      fun i _ => (hX i).integrable_exp_mul_sq ht2
  refine (measure_le_le_exp_mul_mgf _ (by linarith) hint).trans ?_
  have hsum : mgf (fun ω => ∑ i, X i ω ^ 2) P (-t) ≤
      exp (Fintype.card ι * (-t + t ^ 2 + 3 / 2 * t ^ 3)) := by
    have h2 := hind'.mgf_sum₀ hm (t := -t) Finset.univ
    rw [show (∑ i, fun ω => X i ω ^ 2) = fun ω => ∑ i, X i ω ^ 2 by ext; simp] at h2
    rw [h2, ← nsmul_eq_mul, exp_nsmul, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i _ => ?_
    have hi2 : Integrable (fun ω => X i ω ^ 2) P := ((hX i).memLp 2).integrable_sq
    have hi4 : Integrable (fun ω => X i ω ^ 4) P := by
      refine ((hX i).memLp 4).integrable_norm_pow (p := 4) (by norm_num) |>.congr ?_
      exact .of_forall fun ω => by simp [Even.pow_abs (by decide : Even 4)]
    calc mgf (fun ω => X i ω ^ 2) P (-t) ≤
          ∫ ω, (1 + -t * X i ω ^ 2 + t ^ 2 / 2 * X i ω ^ 4) ∂P := by
          refine integral_mono ((hX i).integrable_exp_mul_sq ht2)
            (((integrable_const _).add (hi2.const_mul _)).add (hi4.const_mul _)) fun ω => ?_
          have := exp_neg_le (mul_nonneg ht0 (sq_nonneg (X i ω)))
          simp only [neg_mul]
          refine this.trans (le_of_eq ?_)
          ring
      _ = 1 - t + t ^ 2 / 2 * ∫ ω, X i ω ^ 4 ∂P := by
          rw [integral_combination hi2 hi4, hX2]
          ring
      _ ≤ 1 - t + 3 / 2 * t ^ 2 := by
          have := mul_le_mul_of_nonneg_left (integral_pow_four_le_three (hX i) (hX2 i))
            (by positivity : 0 ≤ t ^ 2 / 2)
          linarith
      _ ≤ _ := quadratic_le_exp ht0 (by linarith)
  refine (mul_le_mul_of_nonneg_left hsum (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, ht]
  refine le_of_eq ?_
  ring

/-- **Both tails.** For `k` independent variables with `E exp (t X_i) ≤ exp (t² / 2)` and
`E X_i² = 1`, and for `0 ≤ δ ≤ 1`, the sum `∑ X_i²` lies between `(1 - δ) k` and `(1 + δ) k` with
the exception of an event of probability at most `2 exp (-k (δ² / 4 - 3 δ³ / 16))`. -/
theorem measureReal_sum_sq_notMem_Icc_le (hind : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) 1 P) (hX2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    P.real {ω | ∑ i, X i ω ^ 2 ∉ Set.Icc ((1 - δ) * Fintype.card ι) ((1 + δ) * Fintype.card ι)} ≤
      2 * exp (-(Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have h2 : {ω | ∑ i, X i ω ^ 2 ∉ Set.Icc ((1 - δ) * (Fintype.card ι : ℝ))
      ((1 + δ) * Fintype.card ι)} ⊆ {ω | ∑ i, X i ω ^ 2 ≤ (1 - δ) * Fintype.card ι} ∪
        {ω | (1 + δ) * Fintype.card ι ≤ ∑ i, X i ω ^ 2} := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
    exact hω ⟨h.1.le, h.2.le⟩
  refine (measureReal_mono h2).trans ((measureReal_union_le _ _).trans ?_)
  have h3 : exp (-(Fintype.card ι * (δ ^ 2 / 4 - δ ^ 3 / 6))) ≤
      exp (-(Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16))) := by
    rw [exp_le_exp, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    linarith [pow_nonneg h0 3]
  linarith [measureReal_sum_sq_le_le hind hX hX2 h0 h1, measureReal_sum_sq_ge_le hind hX h0 h1]

end Sum

end TopComb
