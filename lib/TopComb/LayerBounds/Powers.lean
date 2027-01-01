module

public import TopComb.LayerBounds.Pascal
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The numerical comparison in Theorem 2.1 -/

@[expose] public section

namespace TopComb.LayerBounds

theorem choose_le_rank_pow (p L : ℕ) :
    (L + p).choose p ≤ (p + 1) ^ L := by
  rw [← Nat.choose_symm_add]
  induction L with
  | zero => simp
  | succ L ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos L)
    rw [Nat.succ_add, ← Nat.add_one_mul_choose_eq, pow_succ, mul_assoc]
    calc
      _ ≤ ((p + 1) * (L + 1)) * ((p + 1) ^ L) :=
        Nat.mul_le_mul (by rw [Nat.mul_succ, Nat.succ_mul]; omega) ih
      _ = _ := mul_comm _ _

/-- Theorem 2.1, comparison with the bound with a real exponent. -/
theorem binomial_le_power {x : ℕ} (hx : 0 < x) (p : ℕ) :
    ((x * (Nat.log 2 x + p).choose p : ℕ) : ℝ) ≤
      (x : ℝ) ^ (1 + Real.logb 2 ((p : ℝ) + 1)) := by
  have h : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have hr := Real.rpow_le_rpow (by positivity) h
    (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ (p : ℝ) + 1 by simp))
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hr
  rw [Real.rpow_add (by positivity), Real.rpow_one, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (by exact_mod_cast choose_le_rank_pow p (Nat.log 2 x)) hr

end TopComb.LayerBounds
