module

public import TopComb.StrassenProduct.Program

/-!
# A subcubic charge for every tile

The multiplication exponent is log 7 divided by log 2. The dyadic
tiles used by the ordered reduction need no rounding in the call
accounting.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.StrassenProduct

/-- The exponent of the seven-product algorithm. -/
def exponent : ℝ := Real.log 7 / Real.log 2

theorem base : (2 : ℝ)^exponent = 7 := by
  unfold exponent
  rw [Real.rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
    Real.exp_log (by norm_num)]

theorem exponent_gt : 2 < exponent := by
  by_contra! h
  have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  rw [base,Real.rpow_two] at h'
  norm_num at h'

theorem exponent_lt : exponent < 3 := by
  by_contra! h
  have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  rw [base,Real.rpow_ofNat] at h'
  norm_num at h'

theorem power (d : ℕ) : ((2^d : ℕ) : ℝ)^exponent = 7^d := by
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num),base]

/-- Interpret a dyadic square order as the cost of its block program. -/
def price (b : ℕ) := if b = 0 then 0 else arithmetic (Nat.log 2 b)

theorem price_pow (d : ℕ) : price (2^d) = arithmetic d := by
  rw [price,ite_eq_right (by positivity : (2:ℕ)^d ≠ 0),Nat.log_pow (by norm_num)]

theorem price_le (b : ℕ) : (price b : ℝ) ≤ 7 * (b : ℝ)^exponent := by
  by_cases h : b = 0
  · rw [h,price,ite_eq_left rfl,Nat.cast_zero]
    positivity
  rw [price,ite_eq_right h]
  have h₁ : (arithmetic (Nat.log 2 b) : ℝ) ≤ 7^(Nat.log 2 b + 1) := by
    exact_mod_cast (Nat.le_add_right _ _).trans_eq (exact_cost (Nat.log 2 b))
  refine h₁.trans ?_
  rw [pow_succ,mul_comm,← power]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow (by positivity) _ (by linarith [exponent_gt])
  exact_mod_cast Nat.pow_log_le_self 2 h

end TopComb.StrassenProduct
