module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The divisor bound `τ(n) ≪_ε n^ε`

* `TopComb.NumberTheory.ThreePrimeWindows.card_divisors_le_rpow`: for every `ε > 0` there is
  `C` with `τ(n) ≤ C n^ε` for all `n ≥ 1`;
* `TopComb.NumberTheory.ThreePrimeWindows.pow_cardDistinctFactors_le`: `k^ω(n) ≤ τ(n)^k` for
  `n ≥ 1`, hence `k^ω(n) ≪_{k,ε} n^ε` (`pow_cardDistinctFactors_le_rpow`).

Proof: `τ(n) = ∏_{p^a ∥ n} (a + 1)` and `a + 1 ≤ p^{εa}` as soon as `p^ε ≥ 2`, while for the
finitely many primes `p < 2^{1/ε}` the factor is at most `max(1, 1/(ε log 2)) p^{εa}`.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581 (the bound `d(n) ≪_ε n^ε` used throughout their Sections 3, 4 and 7).
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows

private theorem add_one_le_mul_two_rpow {ε : ℝ} (hε : 0 < ε) (a : ℕ) :
    (a + 1 : ℝ) ≤ max 1 (1 / (ε * Real.log 2)) * (2 : ℝ) ^ (ε * a) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B := max 1 (1 / (ε * Real.log 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : 1 ≤ B * (ε * Real.log 2) := by
    have : 1 / (ε * Real.log 2) ≤ B := le_max_right _ _
    rwa [div_le_iff₀ (by positivity)] at this
  have hexp : 1 + ε * a * Real.log 2 ≤ (2 : ℝ) ^ (ε * a) := by
    rw [Real.rpow_def_of_pos two_pos]
    linarith [Real.add_one_le_exp (Real.log 2 * (ε * a))]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  calc (a + 1 : ℝ) ≤ B * (1 + ε * a * Real.log 2) := by nlinarith
    _ ≤ B * (2 : ℝ) ^ (ε * a) := by gcongr

/-- **Divisor bound.** For every `ε > 0` there is `C > 0` with `τ(n) ≤ C n^ε` for all `n ≥ 1`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set B := max 1 (1 / (ε * Real.log 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  set N := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  refine ⟨B ^ N, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  -- factor-wise bound
  set c : ℕ → ℝ := fun p => if p < N then B else 1
  have hfac : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤ c p * ((p : ℝ) ^ n.factorization p) ^ ε := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    set a := n.factorization p
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (a : ℝ) ε]
    push_cast
    by_cases hpN : p < N
    · simp only [c, hpN, ite_true]
      calc (a + 1 : ℝ) ≤ B * (2 : ℝ) ^ (ε * a) := add_one_le_mul_two_rpow hε a
        _ ≤ B * (p : ℝ) ^ (ε * a) := by
          gcongr
    · simp only [c, hpN, ite_false, one_mul]
      have hpN' : (2 : ℝ) ^ (1 / ε) ≤ p := by
        have := Nat.le_ceil ((2 : ℝ) ^ (1 / ε))
        have : (N : ℝ) ≤ p := by exact_mod_cast not_lt.1 hpN
        linarith
      have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := by gcongr
      calc (a + 1 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.lt_two_pow_self
        _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
        _ = (p : ℝ) ^ (ε * a) := by rw [Real.rpow_mul_natCast (by positivity)]
  have hτ : (n.divisors.card : ℝ) ≤ ∏ p ∈ n.primeFactors,
      c p * ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [Nat.card_divisors hn0]
    push_cast
    exact Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => by exact_mod_cast hfac p hp)
  rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun p _ => by positivity)] at hτ
  have hprod : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  rw [hprod] at hτ
  have hc : ∏ p ∈ n.primeFactors, c p ≤ B ^ N := by
    calc ∏ p ∈ n.primeFactors, c p = ∏ p ∈ n.primeFactors with p < N, B := by
          rw [Finset.prod_filter]
      _ = B ^ (#{p ∈ n.primeFactors | p < N}) := Finset.prod_const _
      _ ≤ B ^ N := by
          apply pow_le_pow_right₀ hB1
          calc #{p ∈ n.primeFactors | p < N} ≤ #(range N) := by
                apply Finset.card_le_card
                intro p hp
                simp only [Finset.mem_filter] at hp
                exact Finset.mem_range.2 hp.2
            _ = N := Finset.card_range N
  calc (n.divisors.card : ℝ) ≤ (∏ p ∈ n.primeFactors, c p) * (n : ℝ) ^ ε := hτ
    _ ≤ B ^ N * (n : ℝ) ^ ε := by gcongr

/-- `k^ω(n) ≤ τ(n)^k` for `n ≥ 1` (`a + 1 ≥ 2` and `2^k ≥ k` at every prime factor). -/
theorem pow_cardDistinctFactors_le (k n : ℕ) (hn : 0 < n) :
    k ^ ArithmeticFunction.cardDistinctFactors n ≤ n.divisors.card ^ k := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Nat.card_divisors hn.ne',
    ← Finset.prod_pow, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun p hp => ?_)
  have hpos : 1 ≤ n.factorization p :=
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn.ne'
      (Nat.dvd_of_mem_primeFactors hp))
  calc k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
    _ ≤ (n.factorization p + 1) ^ k := Nat.pow_le_pow_left (by omega) k

/-- `k^ω(n) ≪_{k,ε} n^ε`. -/
theorem pow_cardDistinctFactors_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (k : ℝ) ^ ArithmeticFunction.cardDistinctFactors n ≤ C * (n : ℝ) ^ ε := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, one_pos, fun n hn => ?_⟩
    have : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
    rcases Nat.eq_zero_or_pos (ArithmeticFunction.cardDistinctFactors n) with h | h
    · rw [h]; simpa using this
    · rw [Nat.cast_zero, zero_pow h.ne']; linarith
  obtain ⟨C, hC, hτ⟩ := card_divisors_le_rpow (ε := ε / k) (by positivity)
  refine ⟨C ^ k, by positivity, fun n hn => ?_⟩
  calc (k : ℝ) ^ ArithmeticFunction.cardDistinctFactors n ≤ (n.divisors.card : ℝ) ^ k := by
        exact_mod_cast pow_cardDistinctFactors_le k n hn
    _ ≤ (C * (n : ℝ) ^ (ε / k)) ^ k := by gcongr; exact hτ n hn
    _ = C ^ k * (n : ℝ) ^ ε := by
        rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity)]

end TopComb.NumberTheory.ThreePrimeWindows
