/-
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Mathlib/NumberTheory/Bertrand.lean, by Patrick Stevens and Bolton Bailey.
The sharpened interval and its proof are additions for arXiv:1510.07984.
-/
module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic

@[expose] public section

/-!
# A sharpened Bertrand interval

For every natural number `n ≥ 5`, a prime lies in `(n, 2n - 3]`.
This is the prime-gap estimate used after Theorem 5.1 of arXiv:1510.07984.

We adapt Mathlib's Erdős central-binomial argument. If the interval is empty, the
only possible prime above `n` dividing the central binomial coefficient is `2n-1`.
Its entire prime-power factor is at most `2n`. The additional factor still fits
within the analytic estimate for `n ≥ 512`. A finite chain of certified primes
covers the remaining cases.
-/

open scoped Finset

namespace TopComb.BertrandSharp

open Real

theorem real_main_inequality {x : ℝ} (x_large : (512 : ℝ) ≤ x) :
    x * (2 * x) * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x => log x + log (2 * x) +
    √(2 * x) * log (2 * x) - log 4 / 3 * x
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3) := by
    intro x hx
    positivity
  have hf : ∀ x, 0 < x →
      f x = log (x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3)) := by
    intro x hx
    have h2x : 0 < 2 * x := by positivity
    have hr : 0 < (2 * x) ^ √(2 * x) := rpow_pos_of_pos h2x _
    rw [log_div (mul_pos (mul_pos hx h2x) hr).ne' (rpow_pos_of_pos four_pos _).ne',
      log_mul (mul_pos hx h2x).ne' hr.ne', log_mul hx.ne' h2x.ne',
      log_rpow h2x, log_rpow zero_lt_four]
    dsimp [f]
    ring
  have hx : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div,
    ← rpow_sub four_pos, ← mul_div 2 x, mul_div_left_comm, ← mul_one_sub,
    (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3), mul_one_div,
    ← log_nonpos_iff (hf' x hx).le, ← hf x hx]
  have hlog : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) log :=
    strictConcaveOn_log_Ioi.concaveOn.subset
      (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
  have hlog2 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x => log (2 * x)) := by
    apply ConcaveOn.congr (concaveOn_const (log 2) (convex_Ioi (0.5 : ℝ)) |>.add hlog)
    intro x hx
    exact (log_mul (by norm_num) (by linarith [show (0.5 : ℝ) < x from hx])).symm
  have h : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · exact hlog.add hlog2
      · convert!
          ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
            ((2 : ℝ) • LinearMap.id))) using 1
        ext x
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul]
        rw [← mul_lt_mul_iff_right₀ (two_pos)]
        norm_num1
        rfl
    apply ConvexOn.smul
    · change 0 ≤ Real.log 4 / (3 : ℝ)
      positivity
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0
      (h4.trans h3)).trans h4
  refine ⟨18, 512, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have hs : √(2 * 18 : ℝ) = 6 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), hs,
      one_le_div (by norm_num1)]
    norm_num1
  · have hs : √(2 * 512) = 32 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, hs,
      div_le_one (by positivity)]
    conv in 512 => equals 2 ^ 9 => norm_num1
    conv in 2 * 512 => equals 2 ^ 10 => norm_num1
    conv in 2 * 512 => equals 2 ^ 10 => norm_num1
    conv in 32 => rw [← Nat.cast_ofNat]
    rw [rpow_natCast, ← pow_mul, ← pow_add, ← pow_add]
    conv in 4 => equals 2 ^ (2 : ℝ) => rw [rpow_two]; norm_num1
    rw [← rpow_mul, ← rpow_natCast]
    on_goal 1 => apply rpow_le_rpow_of_exponent_le
    all_goals norm_num1

theorem nat_main_inequality {n : ℕ} (hn : 512 ≤ n) :
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine le_trans ?_ (real_main_inequality (mod_cast hn))
  gcongr
  · exact_mod_cast (show 0 < 2 * n by omega)
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num
  · exact Nat.cast_div_le.trans (by norm_cast)

open Nat

theorem centralBinom_factorization_small (n : ℕ) (hn : 5 ≤ n)
    (no_prime : ∀ p : ℕ, p.Prime → n < p → 2 * n - 3 < p) :
    centralBinom n = (2 * n - 1) ^ (centralBinom n).factorization (2 * n - 1) *
      ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p := by
  have hnot : 2 * n - 1 ∉ Finset.range (2 * n / 3 + 1) := by
    simp only [Finset.mem_range]
    omega
  rw [← Finset.prod_insert (f := fun p => p ^ (centralBinom n).factorization p) hnot]
  refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
  apply Finset.prod_subset
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_range] at hx ⊢
    omega
  intro x hx hnot
  simp only [Finset.mem_range, Finset.mem_insert, not_or] at hx hnot
  have hnx : 2 * n < 3 * x := by omega
  by_cases hp : x.Prime
  · have hxn : x ≤ n := by
      by_contra h
      have hbig := no_prime x hp (by omega)
      rcases hp.eq_two_or_odd with htwo | hodd
      · omega
      · omega
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
      (by omega) hxn hnx, Nat.pow_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp, Nat.pow_zero]

theorem centralBinom_le_of_no_prime (n : ℕ) (hn : 5 ≤ n)
    (no_prime : ∀ p : ℕ, p.Prime → n < p → 2 * n - 3 < p) :
    centralBinom n ≤ (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have hnpos : 0 < n := by omega
  have h2n : 1 ≤ 2 * n := by omega
  rw [centralBinom_factorization_small n hn no_prime, mul_assoc]
  apply mul_le_mul'
  · exact pow_factorization_choose_le (mul_pos two_pos hnpos)
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have heq : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ hp => ?_
    contrapose hp
    dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom hp, Nat.pow_zero]
  rw [← heq, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos hnpos)
    have hcard : #(Finset.Icc 1 (Nat.sqrt (2 * n))) = Nat.sqrt (2 * n) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ h2n ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

theorem exists_prime_sharp_eventually (n : ℕ) (hn : 512 ≤ n) :
    ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n - 3 := by
  have hlt : 4 ^ n < n * n.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  contrapose! hlt
  have hbin := centralBinom_le_of_no_prime n (by omega) hlt
  calc
    n * n.centralBinom ≤ n * ((2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) :=
      Nat.mul_le_mul_left n hbin
    _ = n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring
    _ ≤ 4 ^ n := nat_main_inequality hn

theorem exists_prime_sharp_succ {n : ℕ} (q : ℕ) {p : ℕ} (hp : p.Prime)
    (hcover : p ≤ 2 * q - 3)
    (H : n < q → ∃ p, p.Prime ∧ n < p ∧ p ≤ 2 * n - 3) (hn : n < p) :
    ∃ p, p.Prime ∧ n < p ∧ p ≤ 2 * n - 3 := by
  by_cases hq : n < q
  · exact H hq
  · exact ⟨p, hp, hn, hcover.trans (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt hq)) 3)⟩

/-- A sharpened form of Bertrand's postulate, excluding the last three integers.
The proof follows Mathlib's central-binomial proof, allowing the exceptional prime `2n-1`.
-/
theorem exists_prime_lt_and_le_two_mul_sub_three {n : ℕ} (hn : 5 ≤ n) :
    ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n - 3 := by
  by_cases hlarge : 512 ≤ n
  · exact exists_prime_sharp_eventually n hlarge
  have hsmall : n < 883 := by omega
  revert hsmall
  open Lean Elab Tactic in
  run_tac do
    for i in [443, 223, 113, 59, 31, 19, 11, 7] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine exists_prime_sharp_succ $i (by norm_num) (by norm_num) ?_)
  intro hsmall
  exact ⟨7, by norm_num, hsmall, by omega⟩

end TopComb.BertrandSharp

namespace TopComb

/-- For `n ≥ 5`, a prime lies in `(n, 2n - 3]`.
This strengthens the interval in Bertrand's postulate by three integers. -/
theorem exists_prime_lt_and_le_two_mul_sub_three {n : ℕ} (hn : 5 ≤ n) :
    ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n - 3 :=
  BertrandSharp.exists_prime_lt_and_le_two_mul_sub_three hn

/-- The interval used after Theorem 5.1 of arXiv:1510.07984. -/
theorem exists_prime_ge_and_le_two_mul_sub_five {r : ℕ} (hr : 6 ≤ r) :
    ∃ p, Nat.Prime p ∧ r ≤ p ∧ p ≤ 2 * r - 5 := by
  obtain ⟨p, hp, hlo, hhi⟩ :=
    exists_prime_lt_and_le_two_mul_sub_three (n := r - 1) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

end TopComb
