module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Limits of binomial coefficients and the constant `e²`

* `TopComb.ShatterHelly.tendsto_choose_mul_div_pow`: `C(a m, k) / m^k → a^k / k!` as `m → ∞`.
* `TopComb.ShatterHelly.add_two_pow_le`: `(k + 2)^k ≤ e² k^k`, that is, `(1 + 2/k)^k ≤ e²`.
* `TopComb.ShatterHelly.two_mul_exp_two_lt`: `2 e² < 15`.
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace TopComb.ShatterHelly

/-- `(a m - i) / m → a` as `m → ∞`, with the truncated subtraction of natural numbers. -/
theorem tendsto_natSub_div (a i : ℕ) :
    Tendsto (fun m : ℕ => ((a * m - i : ℕ) : ℝ) / m) atTop (𝓝 (a : ℝ)) := by
  have hlow : Tendsto (fun m : ℕ => (a : ℝ) - (i : ℝ) / m) atTop (𝓝 (a : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm']
    have : a * m ≤ (a * m - i) + i := le_tsub_add
    exact_mod_cast this
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_iff₀ hm']
    exact_mod_cast Nat.sub_le (a * m) i

/-- **Asymptotics of binomial coefficients.** `C(a m, k) / m^k → a^k / k!` as `m → ∞`. -/
theorem tendsto_choose_mul_div_pow (a k : ℕ) :
    Tendsto (fun m : ℕ => ((a * m).choose k : ℝ) / (m : ℝ) ^ k) atTop
      (𝓝 ((a : ℝ) ^ k / k.factorial)) := by
  have hprod : Tendsto (fun m : ℕ => ∏ i ∈ range k, ((a * m - i : ℕ) : ℝ) / m) atTop
      (𝓝 (∏ _i ∈ range k, (a : ℝ))) :=
    tendsto_finsetProd _ fun i _ => tendsto_natSub_div a i
  rw [prod_const, card_range] at hprod
  refine (hprod.div_const (k.factorial : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hd : ((a * m).descFactorial k : ℝ) = k.factorial * (a * m).choose k := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (a * m) k
  rw [prod_div_distrib, prod_const, card_range, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, hd]
  field_simp

/-- `(k + 2)^k ≤ e² k^k`, that is, `(1 + 2/k)^k ≤ e²`. -/
theorem add_two_pow_le (k : ℕ) : ((k : ℝ) + 2) ^ k ≤ Real.exp 2 * (k : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k : ℝ) + 2 = k * (2 / k + 1) := by field_simp; ring
  have h2 : (2 / k + 1 : ℝ) ^ k ≤ Real.exp (2 / k) ^ k :=
    pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk'.ne'] at h2
  rw [h1, mul_pow, mul_comm (Real.exp 2)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `2 e² < 15`. -/
theorem two_mul_exp_two_lt : 2 * Real.exp 2 < 15 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [h]
  nlinarith

end TopComb.ShatterHelly
