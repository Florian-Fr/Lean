module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import TopComb.BorsukPartition.BinomialQuotient
public import TopComb.BorsukPartition.Construction

@[expose] public section

/-!
# The growth of Borsuk numbers

J. Kahn and G. Kalai, *A counterexample to Borsuk's conjecture* (arXiv:math/9307229), prove that the
smallest number `f(d)` of parts of smaller diameter that is enough for all bounded sets in `ℝ^d`
satisfies `f(d) ≥ (1.2) ^ √d` for all large `d`.

* `TopComb.BorsukPartition.eventually_exists_finset_rpow_sqrt_le`: the statement for finite sets and
  covers.
* `TopComb.BorsukPartition.eventually_rpow_sqrt_le_euclideanBorsukNumber`: Theorem 1 as printed.

For large `d` the prime number theorem gives a prime `k` with `√d / 2.84 < k ≤ 1.004 * √d / 2.84`.
Then `(4k).choose 2 ≤ 8k² ≤ d`, and the construction for `k` needs at least
`1.68 ^ k ≥ (1.2) ^ (2.84 k) ≥ (1.2) ^ √d` parts.
-/

open Filter Metric

namespace TopComb.BorsukPartition

/-- For all large `d` there is a prime `k` with `√d ≤ 2.84 * k` and `(4k).choose 2 ≤ d + 1`. -/
theorem eventually_exists_prime_sqrt_le :
    ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, k.Prime ∧ √(d : ℝ) ≤ 2.84 * k ∧ (4 * k).choose 2 ≤ d + 1 := by
  have hlim : Tendsto (fun d : ℕ => √(d : ℝ) / 2.84) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  filter_upwards [hlim.eventually
    (Nat.eventually_exists_prime_mem_Ioc (show (0 : ℝ) < 0.004 by norm_num))]
    with d ⟨k, hk, h1, h2⟩
  refine ⟨k, hk, by linarith [(div_lt_iff₀ (show (0 : ℝ) < 2.84 by norm_num)).1 h1], ?_⟩
  have hs : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hs0 := Real.sqrt_nonneg (d : ℝ)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : 2.84 * (k : ℝ) ≤ 1.004 * √d := by norm_num at h2 ⊢; linarith
  have h4 : (2.84 * (k : ℝ)) ^ 2 ≤ (1.004 * √d) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, mul_pow, hs] at h4
  have h5 : (((4 * k).choose 2 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two]
    push_cast
    nlinarith
  exact_mod_cast h5

/-- The comparison of the two exponential functions: `(1.2) ^ (2.84 k) ≤ 1.68 ^ k`. -/
theorem rpow_mul_le_pow (k : ℕ) : (1.2 : ℝ) ^ (2.84 * k : ℝ) ≤ 1.68 ^ k := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by norm_num) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (2.84 : ℝ) * (25 : ℕ) = (71 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- **Theorem 1 of arXiv:math/9307229 for finite sets and covers.** For all large `d` there is a
finite set of positive diameter in `ℝ^d` such that every cover by sets of smaller diameter has at
least `(1.2) ^ √d` members. -/
theorem eventually_exists_finset_rpow_sqrt_le :
    ∀ᶠ d : ℕ in atTop, ∃ K : Finset (EuclideanSpace ℝ (Fin d)),
      0 < diam (K : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ n, IsCoveredBySmaller (K : Set (EuclideanSpace ℝ (Fin d))) n →
        (1.2 : ℝ) ^ √(d : ℝ) ≤ n := by
  filter_upwards [eventually_exists_prime_sqrt_le] with d ⟨k, hk, h1, h2⟩
  obtain ⟨K, hpos, hK⟩ := exists_finset_choose_le_mul hk.isPrimePow h2
  refine ⟨K, hpos, fun n hn => ?_⟩
  have hc : (0 : ℝ) < (4 * k - 1).choose (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  calc (1.2 : ℝ) ^ √(d : ℝ) ≤ 1.2 ^ (2.84 * k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ ≤ 1.68 ^ k := rpow_mul_le_pow k
    _ ≤ binomialQuotient k := pow_le_binomialQuotient hk.two_le
    _ ≤ n := by
      rw [binomialQuotient, div_le_iff₀ hc]
      exact_mod_cast hK n hn

/-- **Theorem 1 of J. Kahn and G. Kalai**, *A counterexample to Borsuk's conjecture*
(arXiv:math/9307229). Let `f(d)` be the smallest number `n` such that every set of diameter one in
`ℝ^d` can be partitioned into `n` sets of smaller diameter. Then `f(d) ≥ (1.2) ^ √d` for all
large `d`. -/
theorem eventually_rpow_sqrt_le_euclideanBorsukNumber :
    ∀ᶠ d : ℕ in atTop, (1.2 : ℝ) ^ √(d : ℝ) ≤ euclideanBorsukNumber d := by
  filter_upwards [eventually_exists_finset_rpow_sqrt_le] with d ⟨K, hpos, hK⟩
  exact hK _ ((borsukNumber_le_iff hpos).1 (borsukNumber_le_euclideanBorsukNumber hpos))

end TopComb.BorsukPartition
