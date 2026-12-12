module

public import TopComb.ColoredTverberg.Arithmetic

@[expose] public section

/-!
# Prime-square nondivisibility of the BMZ reference count

For prime `r`, the integer `r! * ((r - 1)!)^d` contains exactly one factor of `r`.
This is the arithmetic obstruction in the cyclic form of Lemma 4.3 of arXiv:1806.02484.
-/

namespace TopComb

/-- The signed BMZ reference count is not divisible by the square of the prime multiplicity;
this is the prime-square count used for Lemma 4.3 of arXiv:1806.02484. -/
theorem not_square_dvd_bmz_count {r d : ℕ} (hr : r.Prime) {κ : ℤ} (hκ : κ * κ = 1) :
    ¬ ((r * r : ℕ) : ℤ) ∣ κ * (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d := by
  intro h
  have h' := dvd_mul_of_dvd_left h κ
  have he : (κ * (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d) * κ =
      (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d := by
    calc
      _ = (κ * κ) * (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d := by ring
      _ = _ := by rw [hκ, one_mul]
  rw [he] at h'
  have hfac : r.factorial = r * (r - 1).factorial := by
    have heq : r = (r - 1) + 1 := by have := hr.two_le; omega
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [← heq]
  have hrz : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hdvd : (r : ℤ) ∣ ((r - 1).factorial : ℤ) ^ (d + 1) := by
    apply (mul_dvd_mul_iff_left hrz).mp
    simpa only [hfac, Nat.cast_mul, mul_assoc, pow_succ'] using h'
  have hnat : r ∣ (r - 1).factorial ^ (d + 1) := by exact_mod_cast hdvd
  have hle := hr.dvd_factorial.mp (hr.dvd_of_dvd_pow hnat)
  have := hr.two_le
  omega

end TopComb
