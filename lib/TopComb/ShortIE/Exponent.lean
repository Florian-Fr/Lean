module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # The exponent of the lower bound

For Theorem 1.2 of arXiv:1207.2591 the Möbius number in dimension
`2k` dominates `m^(2-ε)` once `εk ≥ 5`, using the upper estimate
`m ≤ 2^(k²+2k)`.
-/

@[expose] public section
namespace TopComb.ShortIE

open Real

theorem power_lower {ε : ℝ} {k m : ℕ} (hk : 1 ≤ k) (hε : 5 ≤ ε*k)
    (hm : 1 ≤ m) (hu : m ≤ 2^(k^2+2*k)) :
    (m : ℝ)^(2-ε) ≤ (2 : ℝ)^((2*k).choose 2) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  by_cases he : 2 ≤ ε
  · exact (rpow_le_one_of_one_le_of_nonpos hm' (by linarith)).trans
      (one_le_pow₀ (by norm_num))
  have hc : (2*k).choose 2 = k*(2*k-1) := by
    rw [Nat.choose_two_right,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < ε := by nlinarith
  have h : ((k^2 + 2*k : ℕ) : ℝ) * (2-ε) ≤ (((2*k).choose 2 : ℕ) : ℝ) := by
    rw [hc,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) k)]
  have hu' : (m : ℝ) ≤ (2:ℝ)^(k^2+2*k) := by exact_mod_cast hu
  refine (rpow_le_rpow (by positivity) hu' (by linarith : 0 ≤ 2-ε)).trans ?_
  rw [← Real.rpow_natCast_mul (by norm_num)]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) h).trans_eq
    (Real.rpow_natCast _ _)

end TopComb.ShortIE
