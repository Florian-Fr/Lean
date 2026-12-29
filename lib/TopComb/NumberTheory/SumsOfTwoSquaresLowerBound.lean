module

public import Mathlib.Algebra.Order.Floor.Semifield
public import TopComb.NumberTheory.PrimesInProgressions
public import TopComb.NumberTheory.SumsOfTwoSquaresUpperBound

@[expose] public section

/-!
# The number of sums of two squares: lower bound

`TopComb.TwoSquares.exists_le_ncard_sq_add_sq`: there is a constant `c > 0` such that for all
`x ≥ 1` at least `c x / √(1 + log x)` positive integers up to `x` are sums of two squares. Together
with `TopComb.TwoSquares.ncard_sq_add_sq_le` this gives the order of their number.

Let `V` be the set of the positive integers whose prime factors are all of the form `4 k + 1`; its
elements are sums of two squares. If `m ∈ V` and `p = 4 k + 1` is a prime, then `m p ∈ V`. So the
sum of `log n` over the elements `n ≤ x` of `V` is at least the sum over the elements `m ≤ x` of `V`
of `∑ log p`, where `p ≤ x / m` runs through the primes `4 k + 1`. By the prime number theorem for
arithmetic progressions the inner sum is at least a constant times `x / m` when `x / m` is large,
and the sum of the numbers `1 / m` has the order `√(log x)`
(`TopComb.TwoSquares.log_le_sum_oneModFourIndicator_div_sq`).
-/

open Finset ArithmeticFunction Filter

namespace TopComb.TwoSquares

/-- **Chebyshev's lower bound for the primes `4 k + 1`**: the sum of `log p` over the primes `p ≤ y`
of the form `4 k + 1` is at least a constant times `y`, for large `y`. -/
theorem exists_le_sum_log_primesModEq :
    ∃ Y : ℝ, 2 ≤ Y ∧ ∀ y, Y ≤ y → y / 16 ≤ ∑ p ∈ primesModEq 4 1 ⌊y⌋₊, Real.log p := by
  have h1 := (tendsto_card_primesModEq_floor (d := 4) (a := 1) (by norm_num)
    (by norm_num)).eventually (lt_mem_nhds (a := (1 / 4 : ℝ)) (by
      rw [show Nat.totient 4 = 2 by decide]; norm_num))
  have h2 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (c := 1 / 8) (by norm_num)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max Y 2, le_max_right _ _, fun y hy => ?_⟩
  obtain ⟨h3, h4⟩ := hY y ((le_max_left _ _).trans hy)
  have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    at h4
  rw [lt_div_iff₀ (by positivity)] at h3
  set S := primesModEq 4 1 ⌊y⌋₊
  have hs0 : 0 < √y := Real.sqrt_pos.2 hy0
  have hs := Real.mul_self_sqrt hy0.le
  -- the primes above the square root
  have h5 : (#S : ℝ) ≤ √y + #(S.filter fun p : ℕ => √y < p) := by
    have h6 : #(S.filter fun p : ℕ => ¬ √y < p) ≤ ⌊√y⌋₊ := by
      refine (card_le_card (t := Ioc 0 ⌊√y⌋₊) fun p hp => ?_).trans_eq (by simp)
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      exact mem_Ioc.2 ⟨(mem_primesModEq.1 hp1).1.pos, Nat.le_floor (not_lt.1 hp2)⟩
    have h7 := card_filter_add_card_filter_not (s := S) fun p : ℕ => √y < p
    have h8 : (#(S.filter fun p : ℕ => ¬ √y < p) : ℝ) ≤ √y :=
      (Nat.cast_le.2 h6).trans (Nat.floor_le hs0.le)
    have h9 : (#(S.filter fun p : ℕ => √y < p) : ℝ) +
        #(S.filter fun p : ℕ => ¬ √y < p) = #S := by exact_mod_cast h7
    linarith
  have h6 : #(S.filter fun p : ℕ => √y < p) * (Real.log y / 2) ≤ ∑ p ∈ S, Real.log p := by
    calc _ = ∑ p ∈ S.filter fun p : ℕ => √y < p, Real.log y / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S.filter fun p : ℕ => √y < p, Real.log p := by
          refine sum_le_sum fun p hp => ?_
          rw [← Real.log_sqrt hy0.le]
          exact Real.log_le_log hs0 (mem_filter.1 hp).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
          Real.log_natCast_nonneg p
  have h7 : 1 / 4 * (y / Real.log y) * (Real.log y / 2) = y / 8 := by
    field_simp
    norm_num
  have h8 : √y * Real.log y ≤ y / 8 := by nlinarith
  have h9 : (1 / 4 * (y / Real.log y) - √y) * (Real.log y / 2) ≤
      #(S.filter fun p : ℕ => √y < p) * (Real.log y / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [sub_mul, h7] at h9
  linarith

/-- The sum of `log n` over the numbers `n ≤ N` whose prime factors are all of the form `4 k + 1`,
from below. -/
theorem sum_mul_sum_log_le (N : ℕ) :
    ∑ m ∈ Ioc 0 N, oneModFourIndicator m * ∑ p ∈ primesModEq 4 1 (N / m), Real.log p ≤
      ∑ n ∈ Ioc 0 N, oneModFourIndicator n * Real.log n := by
  let u : ArithmeticFunction ℝ := ⟨oneModFourIndicator, by simp [oneModFourIndicator]⟩
  let l : ArithmeticFunction ℝ := ⟨fun n => if n.Prime ∧ n ≡ 1 [MOD 4] then Real.log n else 0,
    by simp⟩
  have hu (n : ℕ) : u n = oneModFourIndicator n := rfl
  have hl (n : ℕ) : l n = if n.Prime ∧ n ≡ 1 [MOD 4] then Real.log n else 0 := rfl
  have h1 (M : ℕ) : ∑ p ∈ primesModEq 4 1 M, Real.log p = ∑ n ∈ Ioc 0 M, l n := by
    simp_rw [hl]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    rw [mem_primesModEq, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.pos, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1.2, h.2.2⟩⟩
  simp_rw [h1, ← hu]
  rw [← sum_Ioc_mul_eq_sum_sum]
  refine sum_le_sum fun n hn => ?_
  have hn0 : n ≠ 0 := (mem_Ioc.1 hn).1.ne'
  rw [mul_comm u, ArithmeticFunction.mul_apply, ← vonMangoldt_sum, mul_sum,
    Nat.sum_divisorsAntidiagonal fun d e => l d * u e]
  refine sum_le_sum fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  rw [hl, hu, hu]
  split_ifs with h
  · rw [vonMangoldt_apply_prime h.1, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg d)
    rw [oneModFourIndicator, oneModFourIndicator]
    split_ifs with h2 h3 h3
    · exact le_rfl
    · refine absurd ⟨hn0, ?_⟩ h3
      rw [← Nat.mul_div_cancel' hd']
      refine PrimeFactorsOneModFour.mul (fun q hq => ?_) h2.2
      rw [Nat.Prime.primeFactors h.1, mem_singleton] at hq
      exact hq ▸ h.2
    · exact zero_le_one
    · exact le_rfl
  · rw [zero_mul]
    exact mul_nonneg (oneModFourIndicator_nonneg n) vonMangoldt_nonneg

/-- The number of positive integers up to `x` whose prime factors are all of the form `4 k + 1` is
at least a constant times `x / √(1 + log x)`. -/
theorem exists_le_sum_oneModFourIndicator :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x →
      c * (x / √(1 + Real.log x)) ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, oneModFourIndicator n := by
  obtain ⟨Y, hY2, hY⟩ := exists_le_sum_log_primesModEq
  have hY0 : 0 < Y := by linarith
  refine ⟨min (1 / 80) (1 / Y ^ 2), by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hs1 : 1 ≤ √(1 + Real.log x) := Real.one_le_sqrt.2 (by linarith)
  set N := ⌊x⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff x).2 hx
  rcases lt_or_ge x (Y ^ 2) with hxY | hxY
  · calc _ ≤ 1 / Y ^ 2 * (x / 1) := by
          gcongr
          exact min_le_right _ _
      _ ≤ 1 := by
          rw [div_one, one_div_mul_eq_div, div_le_one (by positivity)]
          exact hxY.le
      _ = oneModFourIndicator 1 := by simp [oneModFourIndicator, PrimeFactorsOneModFour]
      _ ≤ _ := single_le_sum (f := oneModFourIndicator)
          (fun n _ => oneModFourIndicator_nonneg n) (mem_Ioc.2 ⟨one_pos, hN⟩)
  have hY4 : 4 ≤ Y ^ 2 := by nlinarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  set M := ⌊x / Y⌋₊
  set S := ∑ m ∈ Ioc 0 M, oneModFourIndicator m / m
  have hS0 : 0 ≤ S := sum_nonneg fun m _ => div_nonneg (oneModFourIndicator_nonneg m) m.cast_nonneg
  -- the weighted count from below
  have h1 : x / 16 * S ≤ Real.log x * ∑ n ∈ Ioc 0 N, oneModFourIndicator n := by
    calc x / 16 * S = ∑ m ∈ Ioc 0 M, oneModFourIndicator m * (x / m / 16) := by
          rw [mul_sum]
          exact sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m ∈ Ioc 0 M,
          oneModFourIndicator m * ∑ p ∈ primesModEq 4 1 (N / m), Real.log p := by
          refine sum_le_sum fun m hm => ?_
          refine mul_le_mul_of_nonneg_left ?_ (oneModFourIndicator_nonneg m)
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.1 hm).1
          have hm1 : (m : ℝ) ≤ x / Y := (Nat.le_floor_iff (by positivity)).1 (mem_Ioc.1 hm).2
          rw [← Nat.floor_div_natCast]
          refine hY _ ?_
          rw [le_div_iff₀ hm0, mul_comm]
          rwa [le_div_iff₀ hY0] at hm1
      _ ≤ ∑ m ∈ Ioc 0 N,
          oneModFourIndicator m * ∑ p ∈ primesModEq 4 1 (N / m), Real.log p := by
          refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono ?_))
            fun m _ _ => mul_nonneg (oneModFourIndicator_nonneg m)
              (sum_nonneg fun p _ => Real.log_natCast_nonneg p)
          exact div_le_self hx0.le (by linarith)
      _ ≤ ∑ n ∈ Ioc 0 N, oneModFourIndicator n * Real.log n := sum_mul_sum_log_le N
      _ ≤ _ := by
          rw [mul_sum]
          refine sum_le_sum fun n hn => ?_
          obtain ⟨hn0, hnN⟩ := mem_Ioc.1 hn
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (oneModFourIndicator_nonneg n)
          exact Real.log_le_log (by exact_mod_cast hn0) ((Nat.le_floor_iff hx0.le).1 hnN)
  have h2 : √(Real.log x) ≤ 5 * S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 := log_le_sum_oneModFourIndicator_div_sq M
    have h4 : Real.log (x / Y) ≤ Real.log (M + 1) :=
      Real.log_le_log (by positivity) (Nat.lt_floor_add_one _).le
    have h5 : 2 * Real.log Y ≤ Real.log x := by
      have := Real.log_le_log (by positivity) hxY
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    rw [Real.log_div hx0.ne' hY0.ne'] at h4
    have h6 : 0 ≤ S ^ 2 := sq_nonneg S
    change Real.log (M + 1) ≤ 12 * S ^ 2 at h3
    nlinarith
  have hs0 : 0 < √(Real.log x) := Real.sqrt_pos.2 hlog0
  have hs := Real.mul_self_sqrt hlog0.le
  calc min (1 / 80) (1 / Y ^ 2) * (x / √(1 + Real.log x)) ≤ 1 / 80 * (x / √(Real.log x)) := by
        gcongr
        · exact min_le_left _ _
        · linarith
    _ ≤ _ := by
        rw [mul_div_assoc', div_le_iff₀ hs0]
        refine le_of_mul_le_mul_right ?_ hs0
        calc 1 / 80 * x * √(Real.log x) ≤ 1 / 80 * x * (5 * S) := by gcongr
          _ = x / 16 * S := by ring
          _ ≤ _ := h1
          _ = _ := by
            rw [mul_assoc, hs, mul_comm]

/-- **The number of sums of two squares**, lower bound: there is a constant `c > 0` such that for
all `x ≥ 1` at least `c x / √(1 + log x)` positive integers up to `x` are sums of two squares. -/
theorem exists_le_ncard_sq_add_sq :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x → c * (x / √(1 + Real.log x)) ≤
      {m : ℕ | m ≠ 0 ∧ (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.ncard := by
  obtain ⟨c, hc, h⟩ := exists_le_sum_oneModFourIndicator
  refine ⟨c, hc, fun x hx => (h x hx).trans ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have h1 : ∑ n ∈ Ioc 0 ⌊x⌋₊, oneModFourIndicator n =
      #((Ioc 0 ⌊x⌋₊).filter PrimeFactorsOneModFour) := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun n hn => ?_
    simp [oneModFourIndicator, (mem_Ioc.1 hn).1.ne']
  rw [h1, ← Set.ncard_coe_finset, Nat.cast_le]
  refine Set.ncard_le_ncard (fun n hn => ?_) ((finite_toSet (Ioc 0 ⌊x⌋₊)).subset ?_)
  · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hn)
    obtain ⟨h4, h5⟩ := mem_Ioc.1 h2
    refine ⟨h4.ne', (Nat.le_floor_iff hx0).1 h5, Nat.eq_sq_add_sq_iff.2 fun q hq hq3 => ?_⟩
    have := h3 q hq
    omega
  · rintro m ⟨h2, h3, -⟩
    exact mem_coe.2 (mem_Ioc.2 ⟨Nat.pos_of_ne_zero h2, Nat.le_floor h3⟩)

end TopComb.TwoSquares
