module

public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Sums over the binary digits of a number

Write `k = ∑ 2^m`, where `m` runs through the positions of the ones in the binary expansion of `k`
(`Nat.bitIndices k`), and let `α(k)` be the number of ones, that is, the sum of the binary digits
(`RegularMaps.sum_digits_two`). The two estimates of this file evaluate the sums in Corollary 6.14
of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology
of configuration spaces mod 2* (2021), arXiv:2004.12350:

* `RegularMaps.le_sum_regular`:
  `∑ (c (2^m - 1) - 2 (2^{m-1} - 1) e) ≥ (c - e) (k - α(k)) + e (α(k) - ε(k))`, `ε(k) = k mod 2`;
* `RegularMaps.le_sum_skew`: `∑ (c (2^m - 1) - 2 (2^m - 1) e) ≥ (c - 2e) (k - α(k))`.
-/

@[expose] public section

namespace TopComb.RegularMaps

/-- The sum of the binary digits is the number of ones. -/
theorem sum_digits_two (k : ℕ) : (Nat.digits 2 k).sum = k.bitIndices.length := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.digits_def' one_lt_two hk, List.sum_cons, ih _ (by omega)]
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [Nat.bitIndices_two_mul, List.length_map, Nat.mul_mod_right,
          Nat.mul_div_cancel_left _ two_pos, zero_add]
      · rw [Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map,
          show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega, add_comm]

/-- `∑ (2^m - 1) = k - α(k)`. -/
theorem sum_map_two_pow_sub_one (L : List ℕ) :
    (L.map fun m => 2 ^ m - 1).sum + L.length = (L.map fun m => 2 ^ m).sum := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The number of ones in positions `m ≥ 1` is `α(k) - ε(k)`. -/
theorem sum_map_ite (k e : ℕ) :
    (k.bitIndices.map fun m => if m = 0 then 0 else e).sum =
      e * (k.bitIndices.length - k % 2) := by
  have h : ∀ L : List ℕ, ((L.map (· + 1)).map fun m => if m = 0 then 0 else e).sum =
      e * L.length := fun L => by
    induction L with
    | nil => rfl
    | cons m L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons,
        ite_eq_right (by omega)]
      ring
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [Nat.bitIndices_two_mul, h, List.length_map, Nat.mul_mod_right, Nat.sub_zero]
  · rw [Nat.bitIndices_two_mul_add_one, List.map_cons, List.sum_cons, h, List.length_cons,
      List.length_map, show (2 * n + 1) % 2 = 1 by omega, ite_eq_left rfl, zero_add,
      Nat.add_sub_cancel]

/-- The sum of the lower bounds for the degrees in the regular case. -/
theorem le_sum_regular {c e : ℕ} (he : e ≤ c) (k : ℕ) :
    (c - e) * (k - (Nat.digits 2 k).sum) + e * ((Nat.digits 2 k).sum - k % 2) ≤
      (k.bitIndices.map fun m => c * (2 ^ m - 1) - 2 * (2 ^ (m - 1) - 1) * e).sum := by
  have h1 := sum_map_two_pow_sub_one k.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices] at h1
  rw [sum_digits_two, ← sum_map_ite, show k - k.bitIndices.length =
    (k.bitIndices.map fun m => 2 ^ m - 1).sum by omega, ← List.sum_map_mul_left,
    ← List.sum_map_add]
  refine List.sum_le_sum fun m _ => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.one_le_two_pow (n := n))
    rw [ite_eq_right (by omega), Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ, hq,
      show (1 + q) * 2 - 1 = 2 * q + 1 by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    refine Nat.le_sub_of_add_le (le_of_eq ?_)
    ring

/-- The sum of the lower bounds for the degrees in the skew case. -/
theorem le_sum_skew (c e k : ℕ) :
    (c - 2 * e) * (k - (Nat.digits 2 k).sum) ≤
      (k.bitIndices.map fun m => c * (2 ^ m - 1) - 2 * (2 ^ m - 1) * e).sum := by
  have h1 := sum_map_two_pow_sub_one k.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices] at h1
  rw [sum_digits_two, show k - k.bitIndices.length =
    (k.bitIndices.map fun m => 2 ^ m - 1).sum by omega, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun m _ => le_of_eq ?_
  rw [Nat.sub_mul]
  congr 1
  ring

end TopComb.RegularMaps
