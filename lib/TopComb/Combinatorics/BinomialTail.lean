module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Upper tails of binomial coefficients

The Chernoff bound for the upper tail of the binomial coefficients, without probability spaces:
for `m / 2 ≤ a`,
`∑_{i ≥ a} C(m, i) ≤ 2^m exp(-2 (a - m/2)² / m)` (`sum_choose_filter_le`), and the form with
integer threshold `∑_{k < i ≤ m} C(m, i) ≤ 2^m exp(-2 (k + 1 - m/2)² / m)` (`sum_choose_Ioc_le`).

The proof is the exponential moment method: for `λ ≥ 0`,
`∑_{i ≥ a} C(m, i) ≤ e^{-λa} (1 + e^λ)^m` (`sum_choose_filter_le_exp_mul`), then
`1 + e^λ = 2 e^{λ/2} cosh (λ/2) ≤ 2 e^{λ/2 + λ²/8}` and `λ = 4 (a - m/2) / m`. This is the
Chernoff step in the proof of Claim 23 of arXiv:2604.01510 (F. Frick, K. Hosseini, A. Vasileuski).
-/

noncomputable section

open Finset Real

namespace TopComb

/-- **Exponential moment bound.** For `λ ≥ 0`, `∑_{a ≤ i ≤ m} C(m, i) ≤ e^{-λa} (1 + e^λ)^m`. -/
theorem sum_choose_filter_le_exp_mul (m : ℕ) (a : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∑ i ∈ (range (m + 1)).filter (fun i : ℕ => a ≤ i), (m.choose i : ℝ) ≤
      exp (-(l * a)) * (1 + exp l) ^ m := by
  have hsum : (1 + exp l) ^ m = ∑ i ∈ range (m + 1), exp l ^ i * (m.choose i : ℝ) := by
    rw [add_comm, add_pow]
    simp
  rw [hsum, mul_sum]
  calc ∑ i ∈ (range (m + 1)).filter (fun i : ℕ => a ≤ i), (m.choose i : ℝ)
      ≤ ∑ i ∈ (range (m + 1)).filter (fun i : ℕ => a ≤ i),
          exp (-(l * a)) * (exp l ^ i * (m.choose i : ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        have hai : a ≤ i := (mem_filter.1 hi).2
        have h1 : 1 ≤ exp (-(l * a)) * exp l ^ i := by
          rw [← exp_nat_mul, ← exp_add, one_le_exp_iff]
          nlinarith
        have h0 : (0 : ℝ) ≤ m.choose i := Nat.cast_nonneg _
        nlinarith
    _ ≤ ∑ i ∈ range (m + 1), exp (-(l * a)) * (exp l ^ i * (m.choose i : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity

/-- `1 + e^λ ≤ 2 e^{λ/2 + λ²/8}`, from `cosh x ≤ e^{x²/2}`. -/
private theorem one_add_exp_le (l : ℝ) : 1 + exp l ≤ 2 * exp (l / 2 + l ^ 2 / 8) := by
  have h := cosh_le_exp_half_sq (l / 2)
  rw [cosh_eq] at h
  have e1 : exp (l / 2) * exp (l / 2) = exp l := by rw [← exp_add]; ring_nf
  have e2 : exp (l / 2) * exp (-(l / 2)) = 1 := by rw [← exp_add]; simp
  have e3 : exp (l / 2 + l ^ 2 / 8) = exp (l / 2) * exp ((l / 2) ^ 2 / 2) := by
    rw [← exp_add]; ring_nf
  rw [e3]
  have hp : 0 < exp (l / 2) := exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/-- **Chernoff bound for binomial coefficients.** For `m / 2 ≤ a`,
`∑_{a ≤ i ≤ m} C(m, i) ≤ 2^m exp(-2 (a - m/2)² / m)` (for `m = 0` the right side is `1`). -/
theorem sum_choose_filter_le (m : ℕ) {a : ℝ} (ha : (m : ℝ) / 2 ≤ a) :
    ∑ i ∈ (range (m + 1)).filter (fun i : ℕ => a ≤ i), (m.choose i : ℝ) ≤
      2 ^ m * exp (-2 * (a - m / 2) ^ 2 / m) := by
  set d := a - m / 2 with hd
  have hd0 : 0 ≤ d := by linarith
  set l := 4 * d / m with hl
  have hl0 : 0 ≤ l := by positivity
  refine (sum_choose_filter_le_exp_mul m a hl0).trans ?_
  have hpow : (1 + exp l) ^ m ≤ (2 * exp (l / 2 + l ^ 2 / 8)) ^ m :=
    pow_le_pow_left₀ (by positivity) (one_add_exp_le l) m
  calc exp (-(l * a)) * (1 + exp l) ^ m
      ≤ exp (-(l * a)) * (2 * exp (l / 2 + l ^ 2 / 8)) ^ m :=
        mul_le_mul_of_nonneg_left hpow (exp_pos _).le
    _ = 2 ^ m * exp (-(l * a) + m * (l / 2 + l ^ 2 / 8)) := by
        rw [mul_pow, ← exp_nat_mul, exp_add]; ring
    _ = 2 ^ m * exp (-2 * d ^ 2 / m) := by
        congr 2
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · simp [hl, h0]
        · have hm : (m : ℝ) ≠ 0 := by positivity
          rw [hl, hd]
          field_simp
          ring

/-- **Chernoff bound, integer threshold.** For `m / 2 ≤ k + 1`,
`∑_{k < i ≤ m} C(m, i) ≤ 2^m exp(-2 (k + 1 - m/2)² / m)`. -/
theorem sum_choose_Ioc_le (k m : ℕ) (h : (m : ℝ) / 2 ≤ k + 1) :
    ∑ i ∈ Ioc k m, (m.choose i : ℝ) ≤ 2 ^ m * exp (-2 * ((k + 1 : ℝ) - m / 2) ^ 2 / m) := by
  refine le_of_eq_of_le ?_ (sum_choose_filter_le m h)
  congr 1
  ext i
  simp only [mem_Ioc, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by exact_mod_cast h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h2, by omega⟩

end TopComb
