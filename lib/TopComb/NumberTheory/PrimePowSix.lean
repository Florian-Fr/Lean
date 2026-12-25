module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The smallest integer `≥ 2` that is not a prime power

`6` is the smallest integer `r ≥ 2` that is not a prime power (`six_le_of_not_isPrimePow`,
`not_isPrimePow_six`), the first `r` for which the topological Tverberg conjecture fails.
-/

namespace TopComb

/-- The smallest integer `≥ 2` that is not a prime power is `6`. -/
theorem six_le_of_not_isPrimePow {r : ℕ} (hr : 2 ≤ r) (h : ¬ IsPrimePow r) : 6 ≤ r := by
  by_contra hlt
  interval_cases r
  · exact h Nat.prime_two.isPrimePow
  · exact h Nat.prime_three.isPrimePow
  · exact h ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩
  · exact h Nat.prime_five.isPrimePow

/-- `6` is not a prime power. -/
theorem not_isPrimePow_six : ¬ IsPrimePow 6 := by decide

end TopComb

end
