module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.RingTheory.Binomial
import Mathlib.Data.Nat.Multiplicity

/-!
# The parity of binomial coefficients with integral upper number

For an integer `z` and a natural number `k < 2^s` the parity of the binomial coefficient `C(z, k)`
depends only on `z` modulo `2^s` (`odd_intChoose_add_two_pow_mul_iff`). In particular `C(z, k)` is
odd if `z` is congruent to `k` or to `-1` modulo `2^s` (`odd_intChoose_natCast_add_two_pow_mul`,
`odd_intChoose_neg_one`).
-/

public section

namespace TopComb

open Finset

/-- For `k < 2^s` the parity of `C(z, k)` does not change if `2^s` is added to `z`. -/
theorem odd_intChoose_add_two_pow_iff (z : ℤ) {s k : ℕ} (hk : k < 2 ^ s) :
    Odd (Ring.choose (z + 2 ^ s) k) ↔ Odd (Ring.choose z k) := by
  have h : Even (Ring.choose (z + 2 ^ s) k - Ring.choose z k) := by
    rw [Ring.add_choose_eq k (Commute.all _ _),
      ← Finset.add_sum_erase _ _ (mem_antidiagonal.2 (add_zero k) : (k, 0) ∈ antidiagonal k),
      Ring.choose_zero_right, mul_one, add_sub_cancel_left]
    refine Finset.even_sum _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
    have h3 := mem_antidiagonal.1 h2
    have h4 : p.2 ≠ 0 := fun h0 => h1 (Prod.ext (by simp only; omega) h0)
    have h5 : Even ((2 ^ s).choose p.2) :=
      even_iff_two_dvd.2 (Nat.prime_two.dvd_choose_pow h4 (by omega))
    have h6 : Ring.choose ((2 : ℤ) ^ s) p.2 = ((2 ^ s).choose p.2 : ℕ) := by
      rw [← Ring.choose_natCast]
      push_cast
      rfl
    rw [h6]
    exact ((Int.even_natCast _).2 h5).mul_left _
  rw [Int.even_sub'] at h
  exact h

/-- For `k < 2^s` the parity of `C(z, k)` depends only on `z` modulo `2^s`. -/
theorem odd_intChoose_add_two_pow_mul_iff (z c : ℤ) {s k : ℕ} (hk : k < 2 ^ s) :
    Odd (Ring.choose (z + 2 ^ s * c) k) ↔ Odd (Ring.choose z k) := by
  induction c using Int.induction_on with
  | zero => rw [mul_zero, add_zero]
  | succ c ih => rw [← ih, mul_add, mul_one, ← add_assoc, odd_intChoose_add_two_pow_iff _ hk]
  | pred c ih =>
    rw [← ih, ← odd_intChoose_add_two_pow_iff (z + 2 ^ s * (-(c : ℤ) - 1)) hk]
    ring_nf

/-- `C(k + 2^s c, k)` is odd for `k < 2^s` and all integers `c`. -/
theorem odd_intChoose_natCast_add_two_pow_mul (c : ℤ) {s k : ℕ} (hk : k < 2 ^ s) :
    Odd (Ring.choose ((k : ℤ) + 2 ^ s * c) k) := by
  rw [odd_intChoose_add_two_pow_mul_iff _ _ hk, Ring.choose_natCast, Nat.choose_self]
  exact odd_one

/-- `C(-1, k) = ±1` is odd. -/
theorem odd_intChoose_neg_one (k : ℕ) : Odd (Ring.choose (-1 : ℤ) k) := by
  rw [Ring.choose_neg', Ring.multichoose_one]
  rcases Int.units_eq_one_or (Int.negOnePow k) with h | h <;> rw [h] <;> decide

end TopComb
