module

public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The growth of a quotient of binomial coefficients

For `k ≥ 1` let `Q(k) = (4k - 1).choose (2k - 1) / (4k - 1).choose (k - 1)`. This is the lower bound
for the number of parts in the construction of J. Kahn and G. Kalai (arXiv:math/9307229). The
quotient `Q(k + 1) / Q(k) = 3 (3k + 1) (3k + 2) / (4 (2k + 1)²)` increases to `27 / 16 = 1.6875`.

* `TopComb.BorsukPartition.binomialQuotient_succ`: the formula for the quotient of two consecutive
  terms.
* `TopComb.BorsukPartition.pow_le_binomialQuotient`: `1.68 ^ k ≤ Q(k)` for `k ≥ 2`.
* `TopComb.BorsukPartition.choose_two_le_binomialQuotient`: `(8k).choose 2 ≤ Q(k)` for `k ≥ 17`.
-/

noncomputable section

open Nat

namespace TopComb.BorsukPartition

/-- The quotient of the binomial coefficients `(4k - 1).choose (2k - 1)` and
`(4k - 1).choose (k - 1)`. -/
def binomialQuotient (k : ℕ) : ℝ :=
  (4 * k - 1).choose (2 * k - 1) / (4 * k - 1).choose (k - 1)

theorem binomialQuotient_eq_factorial (l : ℕ) : binomialQuotient (l + 1) =
    (l ! * (3 * l + 3)! : ℕ) / ((2 * l + 1)! * (2 * l + 2)! : ℕ) := by
  have h1 : (4 * l + 3).choose (2 * l + 1) * (2 * l + 1)! * (2 * l + 2)! = (4 * l + 3)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * l + 1 ≤ 4 * l + 3 by omega)
    rwa [show 4 * l + 3 - (2 * l + 1) = 2 * l + 2 by omega] at this
  have h2 : (4 * l + 3).choose l * l ! * (3 * l + 3)! = (4 * l + 3)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show l ≤ 4 * l + 3 by omega)
    rwa [show 4 * l + 3 - l = 3 * l + 3 by omega] at this
  have h : binomialQuotient (l + 1) =
      ((4 * l + 3).choose (2 * l + 1) : ℝ) / (4 * l + 3).choose l := rfl
  have hpos : (0 : ℝ) < (4 * l + 3).choose l := by exact_mod_cast Nat.choose_pos (by omega)
  have hf1 := Nat.factorial_pos (2 * l + 1)
  have hf2 := Nat.factorial_pos (2 * l + 2)
  rw [h, div_eq_div_iff hpos.ne' (by positivity)]
  norm_cast
  rw [← mul_assoc, h1, ← h2]
  ring

/-- The quotient of two consecutive terms: `Q(k + 1) / Q(k)` is equal to
`3 (3k + 1) (3k + 2) / (4 (2k + 1)²)`. -/
theorem binomialQuotient_succ {k : ℕ} (hk : 1 ≤ k) :
    binomialQuotient (k + 1) * (4 * (2 * k + 1) ^ 2) =
      binomialQuotient k * (3 * (3 * k + 1) * (3 * k + 2)) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [binomialQuotient_eq_factorial, binomialQuotient_eq_factorial]
  have e1 : (3 * (l + 1) + 3)! = (3 * l + 6) * ((3 * l + 5) * ((3 * l + 4) * (3 * l + 3)!)) := by
    rw [show 3 * (l + 1) + 3 = 3 * l + 3 + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
  have e2 : (2 * (l + 1) + 1)! = (2 * l + 3) * ((2 * l + 2) * (2 * l + 1)!) := by
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
  have e3 : (2 * (l + 1) + 2)! = (2 * l + 4) * ((2 * l + 3) * (2 * l + 2)!) := by
    rw [show 2 * (l + 1) + 2 = 2 * l + 2 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
  rw [e1, e2, e3, Nat.factorial_succ l]
  have h1 : ((2 * l + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((2 * l + 2)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp
  ring

theorem binomialQuotient_pos {k : ℕ} (hk : 1 ≤ k) : 0 < binomialQuotient k := by
  refine div_pos ?_ ?_ <;> exact_mod_cast Nat.choose_pos (by omega)

theorem mul_binomialQuotient_le {k : ℕ} (hk : 2 ≤ k) :
    1.68 * binomialQuotient k ≤ binomialQuotient (k + 1) := by
  have h := binomialQuotient_succ (by omega : 1 ≤ k)
  have hpos := binomialQuotient_pos (by omega : 1 ≤ k)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : (0 : ℝ) < 4 * (2 * k + 1) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  rw [h, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hpos.le

/-- The exponential lower bound `1.68 ^ k ≤ Q(k)` for `k ≥ 2`. -/
theorem pow_le_binomialQuotient {k : ℕ} (hk : 2 ≤ k) : (1.68 : ℝ) ^ k ≤ binomialQuotient k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [binomialQuotient_eq_factorial]
    norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [pow_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (mul_binomialQuotient_le hk)

/-- For `k ≥ 17` the quotient `Q(k)` is at least `(8k).choose 2`. -/
theorem choose_two_le_binomialQuotient {k : ℕ} (hk : 17 ≤ k) :
    ((8 * k).choose 2 : ℝ) ≤ binomialQuotient k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [binomialQuotient_eq_factorial, le_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : (8 * 17).choose 2 * ((2 * 16 + 1)! * (2 * 16 + 2)!) ≤
      16 ! * (3 * 16 + 3)!)
  | succ k hk ih =>
    refine le_trans ?_ (mul_binomialQuotient_le (by omega))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num))
    have hk' : (17 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    nlinarith

end TopComb.BorsukPartition
