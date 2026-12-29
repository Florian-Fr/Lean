module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.SumTwoSquares
public import TopComb.NumberTheory.PrimeFactorsOneModFour

@[expose] public section

/-!
# The number of sums of two squares: upper bound

`TopComb.TwoSquares.ncard_sq_add_sq_le`: for `x ≥ 1`, at most `62 x / √(1 + log x)` positive
integers up to `x` are sums of two squares. By a theorem of E. Landau their number is asymptotically
equal to a constant times `x / √(log x)`; only the upper bound is proved here, by elementary means.
A lower bound of the same order is in `TopComb/NumberTheory/SumsOfTwoSquaresLowerBound.lean`.

Let `V` be the set of the positive integers whose prime factors are all of the form `4 k + 1`. The
sum of `log n` over the elements `n ≤ x` of `V` is a sum over the products `n = m d`, weighted by
the von Mangoldt function of `d`, and Chebyshev's bound for the inner sum gives at most a constant
times `x ∑ 1 / m`, where `m ≤ x` runs through `V`. The last sum has the order `√(log x)`
(`TopComb.TwoSquares.sum_oneModFourIndicator_div_le`). So `V` has `O(x / √(log x))` elements up to
`x` (`TopComb.TwoSquares.sum_oneModFourIndicator_le`). A positive sum of two squares has the form
`e² v` or `2 e² v` with `v ∈ V`, and the bounds for `x / e²` and `x / (2 e²)` are added up.

## References

* E. Landau, *Über die Einteilung der positiven ganzen Zahlen in vier Klassen nach der Mindestzahl
  der zu ihrer additiven Zusammensetzung erforderlichen Quadrate*, Arch. Math. Phys. (3) 13 (1908),
  305–312.
-/

open Finset ArithmeticFunction

namespace TopComb.TwoSquares

/-- The number of positive integers up to `x` whose prime factors are all of the form `4 k + 1` is
at most a constant times `x / √(1 + log x)`. -/
theorem sum_oneModFourIndicator_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, oneModFourIndicator n ≤
      (Real.log 4 + 5) * √2 * (x / √(1 + Real.log x)) := by
  set N := ⌊x⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff x).2 hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let u : ArithmeticFunction ℝ := ⟨oneModFourIndicator, by simp [oneModFourIndicator]⟩
  have hu (n : ℕ) : u n = oneModFourIndicator n := rfl
  -- the sum weighted by the logarithm
  have h1 : ∑ n ∈ Ioc 0 N, oneModFourIndicator n * Real.log n ≤
      (Real.log 4 + 4) * x * ∑ n ∈ Ioc 0 N, oneModFourIndicator n / n := by
    calc ∑ n ∈ Ioc 0 N, oneModFourIndicator n * Real.log n
        ≤ ∑ n ∈ Ioc 0 N, (u * vonMangoldt) n := by
          refine sum_le_sum fun n hn => ?_
          have hn0 : n ≠ 0 := (mem_Ioc.1 hn).1.ne'
          rw [mul_comm u, ArithmeticFunction.mul_apply, ← vonMangoldt_sum, mul_sum,
            Nat.sum_divisorsAntidiagonal fun d e => vonMangoldt d * u e]
          refine sum_le_sum fun d hd => ?_
          have hd' := Nat.dvd_of_mem_divisors hd
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
          rw [hu, oneModFourIndicator, oneModFourIndicator]
          split_ifs with h2 h3
          · exact le_rfl
          · exact absurd ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd')
              (Nat.pos_of_mem_divisors hd)).ne', h2.2.of_dvd hn0 (Nat.div_dvd_of_dvd hd')⟩ h3
          · exact zero_le_one
          · exact le_rfl
      _ = ∑ m ∈ Ioc 0 N, oneModFourIndicator m * Chebyshev.psi ((N / m : ℕ) : ℝ) := by
          rw [sum_Ioc_mul_eq_sum_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [Chebyshev.psi, Nat.floor_natCast, hu]
      _ ≤ ∑ m ∈ Ioc 0 N, oneModFourIndicator m * ((Real.log 4 + 4) * (x / m)) := by
          refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (oneModFourIndicator_nonneg m)
          refine (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
          have : ((N / m : ℕ) : ℝ) ≤ x / m := Nat.cast_div_le.trans (by gcongr)
          gcongr
      _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun m _ => by ring
  have h2 : (1 + Real.log x) * ∑ n ∈ Ioc 0 N, oneModFourIndicator n ≤
      (Real.log 4 + 5) * x * ∑ n ∈ Ioc 0 N, oneModFourIndicator n / n := by
    have h3 : (1 + Real.log x) * ∑ n ∈ Ioc 0 N, oneModFourIndicator n ≤
        ∑ n ∈ Ioc 0 N, (oneModFourIndicator n * Real.log n + x * (oneModFourIndicator n / n)) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
      have h5 := Real.log_le_sub_one_of_pos (div_pos hx0 hn0)
      rw [Real.log_div hx0.ne' hn0.ne'] at h5
      calc _ = oneModFourIndicator n * (1 + Real.log x) := mul_comm _ _
        _ ≤ oneModFourIndicator n * (Real.log n + x / n) :=
          mul_le_mul_of_nonneg_left (by linarith) (oneModFourIndicator_nonneg n)
        _ = _ := by ring
    rw [sum_add_distrib, ← mul_sum] at h3
    linarith
  have h3 : ∑ n ∈ Ioc 0 N, oneModFourIndicator n / n ≤ √2 * √(1 + Real.log x) := by
    refine (sum_oneModFourIndicator_div_le N).trans ?_
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_sqrt ?_
    have := Real.log_le_log hN0 hNx
    linarith
  have h5 : 0 < 1 + Real.log x := by linarith
  have h6 : 0 < √(1 + Real.log x) := Real.sqrt_pos.2 h5
  rw [mul_div_assoc', le_div_iff₀ h6]
  refine le_of_mul_le_mul_right ?_ h6
  calc _ = (1 + Real.log x) * ∑ n ∈ Ioc 0 N, oneModFourIndicator n := by
        rw [mul_assoc, Real.mul_self_sqrt h5.le, mul_comm]
    _ ≤ _ := h2
    _ ≤ (Real.log 4 + 5) * x * (√2 * √(1 + Real.log x)) := by gcongr
    _ = _ := by ring

/-- A positive sum of two squares has the form `c e² v`, where `c` is `1` or `2` and all prime
factors of `v` are of the form `4 k + 1`. -/
theorem exists_eq_mul_sq_mul {m : ℕ} (hm : m ≠ 0) (h : ∃ a b : ℕ, m = a ^ 2 + b ^ 2) :
    ∃ c e v : ℕ, (c = 1 ∨ c = 2) ∧ e ≠ 0 ∧ v ≠ 0 ∧ PrimeFactorsOneModFour v ∧
      m = c * e ^ 2 * v := by
  obtain ⟨e, b, rfl, hb⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.1 h
  have he : e ≠ 0 := by rintro rfl; simp at hm
  have hb0 : b ≠ 0 := by rintro rfl; simp at hm
  have key (v : ℕ) (hv : v ∣ b) (h2 : ¬ 2 ∣ v) : PrimeFactorsOneModFour v := by
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    have h3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp
      (ZMod.isSquare_neg_one_of_dvd hv hb)
    have h4 : p ≠ 2 := by rintro rfl; exact h2 hp'.2.1
    have := hp'.1.eq_two_or_odd
    omega
  by_cases h2 : 2 ∣ b
  · obtain ⟨v, rfl⟩ := h2
    refine ⟨2, e, v, Or.inr rfl, he, right_ne_zero_of_mul hb0, key v (dvd_mul_left v 2) ?_,
      by ring⟩
    intro h3
    have h4 := ZMod.isSquare_neg_one_of_dvd (mul_dvd_mul_left 2 h3) hb
    revert h4
    decide
  · exact ⟨1, e, b, Or.inl rfl, he, hb0, key b dvd_rfl h2, by ring⟩

/-- The bound of `TopComb.TwoSquares.sum_oneModFourIndicator_le` at `x / k`, in terms of
`x / √(1 + log x)`. -/
theorem sum_oneModFourIndicator_div_real_le {x k : ℝ} (hx : 1 ≤ x) (hk : 1 ≤ k) :
    ∑ n ∈ Ioc 0 ⌊x / k⌋₊, oneModFourIndicator n ≤
      (Real.log 4 + 5) * √2 * (√(2 * √k) / k) * (x / √(1 + Real.log x)) := by
  have hk0 : 0 < k := by linarith
  have hx0 : 0 < x := by linarith
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases h : 1 ≤ x / k
  · refine (sum_oneModFourIndicator_le h).trans ?_
    rw [mul_assoc _ (√(2 * √k) / k)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hl := Real.log_nonneg h
    have hlk := Real.log_nonneg hk
    have h5 : 1 + Real.log k ≤ 2 * √k := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hk0)
      rw [Real.log_sqrt hk0.le] at this
      linarith
    have h6 : √(1 + Real.log x) ≤ √(2 * √k) * √(1 + Real.log (x / k)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt (le_trans ?_ (mul_le_mul_of_nonneg_right h5 (by linarith)))
      have h7 : Real.log x = Real.log k + Real.log (x / k) := by
        rw [Real.log_div hx0.ne' hk0.ne']; ring
      rw [h7]
      nlinarith [mul_nonneg hlk hl]
    have h8 : 0 < √(1 + Real.log (x / k)) := Real.sqrt_pos.2 (by linarith)
    have h9 : 0 < √(1 + Real.log x) := Real.sqrt_pos.2 (by linarith [Real.log_nonneg hx])
    rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc x * (k * √(1 + Real.log x)) ≤ x * (k * (√(2 * √k) * √(1 + Real.log (x / k)))) := by gcongr
      _ = _ := by ring
  · rw [Nat.floor_eq_zero.2 (not_le.1 h)]
    have := Real.log_nonneg hx
    simp only [Ioc_self, sum_empty]
    positivity

/-- **The number of sums of two squares**, upper bound: at most `62 x / √(1 + log x)` positive
integers up to `x` are sums of two squares. -/
theorem ncard_sq_add_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ({m : ℕ | m ≠ 0 ∧ (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.ncard : ℝ) ≤
      62 * (x / √(1 + Real.log x)) := by
  classical
  set N := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  let U (y : ℝ) : Finset ℕ := (Ioc 0 ⌊y⌋₊).filter PrimeFactorsOneModFour
  have hU (y : ℝ) : (#(U y) : ℝ) = ∑ n ∈ Ioc 0 ⌊y⌋₊, oneModFourIndicator n := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun n hn => ?_
    simp [oneModFourIndicator, (mem_Ioc.1 hn).1.ne']
  -- the cover
  have h1 : {m : ℕ | m ≠ 0 ∧ (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2} ⊆
      ((Ioc 0 N).biUnion fun e => ({1, 2} : Finset ℕ).biUnion fun c =>
        (U (x / ((c * e ^ 2 : ℕ) : ℝ))).image fun v => c * e ^ 2 * v : Finset ℕ) := by
    rintro m ⟨hm0, hmx, h⟩
    obtain ⟨c, e, v, hc, he, hv, hP, rfl⟩ := exists_eq_mul_sq_mul hm0 h
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe, coe_image, Set.mem_image]
    have hce : 0 < c * e ^ 2 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hm0)
    have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv
    refine ⟨e, mem_Ioc.2 ⟨Nat.pos_of_ne_zero he, Nat.le_floor (le_trans ?_ hmx)⟩, c,
      by simpa using hc, v, mem_filter.2 ⟨mem_Ioc.2 ⟨hv1, Nat.le_floor ?_⟩, hP⟩, rfl⟩
    · have h2 : e ≤ c * e ^ 2 * v := by
        have : 1 ≤ c := by omega
        nlinarith [Nat.le_self_pow two_ne_zero e, Nat.mul_le_mul this (le_refl (e ^ 2))]
      exact_mod_cast h2
    · rw [le_div_iff₀ (by exact_mod_cast hce), mul_comm]
      exact_mod_cast hmx
  have h2 : {m : ℕ | m ≠ 0 ∧ (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.ncard ≤
      ∑ e ∈ Ioc 0 N, ∑ c ∈ ({1, 2} : Finset ℕ), #(U (x / ((c * e ^ 2 : ℕ) : ℝ))) := by
    refine (Set.ncard_le_ncard h1 (finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact card_biUnion_le.trans (sum_le_sum fun e _ => card_biUnion_le.trans
      (sum_le_sum fun c _ => card_image_le))
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  set K := (Real.log 4 + 5) * √2
  set X := x / √(1 + Real.log x)
  have hX : 0 ≤ X := by positivity
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ K := by positivity
  have hr2 : √2 ≤ 1.41422 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hr3 : √(2 * √2) ≤ 1.6818 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h3 (e : ℕ) (he : e ∈ Ioc 0 N) :
      ∑ c ∈ ({1, 2} : Finset ℕ), (#(U (x / ((c * e ^ 2 : ℕ) : ℝ))) : ℝ) ≤
        K * X * 2.25512 * (1 / ((e : ℝ) * √e)) := by
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast (mem_Ioc.1 he).1
    have he0 : (0 : ℝ) < e := by linarith
    have hse : 0 < √(e : ℝ) := Real.sqrt_pos.2 he0
    have hse2 := Real.sq_sqrt he0.le
    rw [sum_pair (by norm_num), hU, hU]
    have a1 := sum_oneModFourIndicator_div_real_le hx (k := ((1 * e ^ 2 : ℕ) : ℝ))
      (by push_cast; nlinarith)
    have a2 := sum_oneModFourIndicator_div_real_le hx (k := ((2 * e ^ 2 : ℕ) : ℝ))
      (by push_cast; nlinarith)
    have b1 : √(2 * √((1 * e ^ 2 : ℕ) : ℝ)) / ((1 * e ^ 2 : ℕ) : ℝ) =
        √2 * (1 / ((e : ℝ) * √e)) := by
      push_cast
      rw [one_mul, Real.sqrt_sq he0.le, Real.sqrt_mul zero_le_two]
      field_simp
      linear_combination hse2
    have b2 : √(2 * √((2 * e ^ 2 : ℕ) : ℝ)) / ((2 * e ^ 2 : ℕ) : ℝ) =
        √(2 * √2) / 2 * (1 / ((e : ℝ) * √e)) := by
      push_cast
      rw [Real.sqrt_mul zero_le_two ((e : ℝ) ^ 2), Real.sqrt_sq he0.le, ← mul_assoc,
        Real.sqrt_mul (by positivity)]
      field_simp
      linear_combination hse2
    rw [b1] at a1
    rw [b2] at a2
    calc _ ≤ K * X * (√2 + √(2 * √2) / 2) * (1 / ((e : ℝ) * √e)) := by
          refine (add_le_add a1 a2).trans_eq ?_
          ring
      _ ≤ _ := by
          gcongr
          linarith
  calc ({m : ℕ | m ≠ 0 ∧ (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.ncard : ℝ)
      ≤ ∑ e ∈ Ioc 0 N, ∑ c ∈ ({1, 2} : Finset ℕ), (#(U (x / ((c * e ^ 2 : ℕ) : ℝ))) : ℝ) := by
        exact_mod_cast h2
    _ ≤ ∑ e ∈ Ioc 0 N, K * X * 2.25512 * (1 / ((e : ℝ) * √e)) := sum_le_sum h3
    _ ≤ K * X * 2.25512 * 3 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_one_div_mul_sqrt_le N) (by positivity)
    _ ≤ 62 * X := by
        have h5 : Real.log 4 ≤ 1.3863 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          have := Real.log_two_lt_d9
          push_cast
          linarith
        have h6 : K ≤ 6.3863 * 1.41422 := by
          refine mul_le_mul (by linarith) hr2 (by positivity) (by norm_num)
        nlinarith

end TopComb.TwoSquares
