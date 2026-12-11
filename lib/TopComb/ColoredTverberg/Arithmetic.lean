module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Tactic

@[expose] public section

/-! # The prime factorial obstruction in the BMZ signed count -/

namespace TopComb

/-- A unit sign times `r! * ((r-1)!)^d` is not divisible by `r * r!` when `r` is prime. -/
theorem not_dvd_bmz_count {r d : ℕ} (hr : r.Prime) {κ : ℤ} (hκ : κ * κ = 1) :
    ¬ ((r * r.factorial : ℕ) : ℤ) ∣ κ * (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d := by
  intro h
  have h' := dvd_mul_of_dvd_left h κ
  have he : (κ * (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d) * κ =
      (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d := by
    calc
      _ = (κ * κ) * (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d := by ring
      _ = _ := by rw [hκ, one_mul]
  rw [he] at h'
  have hfac : (r.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hdvd : (r : ℤ) ∣ ((r - 1).factorial : ℤ) ^ d := by
    apply (mul_dvd_mul_iff_left hfac).mp
    simpa only [Nat.cast_mul, mul_comm (r : ℤ) (r.factorial : ℤ)] using h'
  have hnat : r ∣ (r - 1).factorial ^ d := by exact_mod_cast hdvd
  have hle := hr.dvd_factorial.mp (hr.dvd_of_dvd_pow hnat)
  have := hr.two_le
  omega

end TopComb
