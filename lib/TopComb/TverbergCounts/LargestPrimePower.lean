module

public import TopComb.TverbergCounts.AveragedRates

/-!
# The largest prime power that divides an integer

The number `b(r)` of arXiv:2610.32086, Section 1, and the inequality `β_r > 1` of Corollary 1.6.

* `TopComb.TverbergCounts.largestPrimePower`: the largest prime power `b(r)` that divides `r`;
* `TopComb.TverbergCounts.three_le_largestPrimePower`: `b(r) ≥ 3` for `r ≥ 3`;
* `TopComb.TverbergCounts.one_lt_blockRate`: `β_r > 1` for `r ≥ 3`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TverbergCounts

variable {r : ℕ}

/-- The largest prime power `b(r)` that divides `r`. It is `0` if `r ≤ 1`. -/
def largestPrimePower (r : ℕ) : ℕ :=
  open Classical in {q ∈ r.divisors | IsPrimePow q}.sup id

theorem le_largestPrimePower (hr : r ≠ 0) {q : ℕ} (hq : IsPrimePow q) (h : q ∣ r) :
    q ≤ largestPrimePower r := by
  classical
  exact le_sup (f := id) (mem_filter.2 ⟨Nat.mem_divisors.2 ⟨h, hr⟩, hq⟩)

/-- For `r ≥ 2` the number `b(r)` is a prime power that divides `r`. -/
theorem largestPrimePower_spec (hr : 2 ≤ r) :
    IsPrimePow (largestPrimePower r) ∧ largestPrimePower r ∣ r := by
  classical
  have h1 : {q ∈ r.divisors | IsPrimePow q}.Nonempty :=
    ⟨r.minFac, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨r.minFac_dvd, by omega⟩,
      (Nat.minFac_prime (by omega)).isPrimePow⟩⟩
  obtain ⟨q, hq, h⟩ := exists_mem_eq_sup _ h1 id
  obtain ⟨h2, h3⟩ := mem_filter.1 hq
  have h4 : largestPrimePower r = q := h
  rw [h4]
  exact ⟨h3, Nat.dvd_of_mem_divisors h2⟩

/-- Every `r ≥ 3` has a prime power divisor `p ^ α` with `α + 1 < p ^ α`. -/
theorem exists_exponent_add_one_lt (hr : 3 ≤ r) :
    ∃ p α, p.Prime ∧ 1 ≤ α ∧ p ^ α ∣ r ∧ α + 1 < p ^ α := by
  rcases r.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨l, rfl⟩ | ⟨p, hp, hpr, ho⟩
  · have hl : 2 ≤ l := by
      by_contra hcon
      interval_cases l <;> omega
    exact ⟨2, 2, Nat.prime_two, by norm_num, pow_dvd_pow 2 hl, by norm_num⟩
  · refine ⟨p, 1, hp, le_rfl, by simpa using hpr, ?_⟩
    have := hp.two_le
    have : p ≠ 2 := by
      rintro rfl
      exact absurd ho (by decide)
    simp only [pow_one]
    omega

/-- `b(r) ≥ 3` for `r ≥ 3`. -/
theorem three_le_largestPrimePower (hr : 3 ≤ r) : 3 ≤ largestPrimePower r := by
  obtain ⟨p, α, hp, hα, hd, h⟩ := exists_exponent_add_one_lt hr
  have := le_largestPrimePower (by omega) (hp.isPrimePow.pow (by omega : α ≠ 0)) hd
  omega

/-- **`β_r > 1` for `r ≥ 3`** (Corollary 1.6 of arXiv:2610.32086). -/
theorem one_lt_blockRate (hr : 3 ≤ r) : 1 < blockRate r := by
  obtain ⟨p, α, hp, hα, ⟨k, hk⟩, h⟩ := exists_exponent_add_one_lt hr
  have hk1 : 1 ≤ k := by
    rcases k.eq_zero_or_pos with rfl | h
    · simp only [mul_zero] at hk
      omega
    · exact h
  have hdec : IsDecomposition r p α k 0 := ⟨hp, hα, hk1, by rw [hk, mul_comm, add_zero]⟩
  refine lt_of_lt_of_le ?_ ((isGreatest_blockRate (by omega)).2 ⟨p, α, k, 0, hdec, rfl⟩)
  have h1 : (1 : ℝ) < (p : ℝ) ^ α / (α + 1) := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast h
  have h2 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  exact Real.one_lt_rpow h1 (by push_cast; linarith)

end TopComb.TverbergCounts
