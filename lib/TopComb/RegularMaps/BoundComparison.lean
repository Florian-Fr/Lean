module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

/-!
# Comparison of lower bounds for regular and skew maps

Let `α(k)` be the sum of the binary digits of `k` and `ε(k) = k mod 2`. For `d ≥ 1` write
`d = 2^t + e` with `0 ≤ e < 2^t`, so that `t = Nat.log 2 d`. Theorem 6.16 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration
spaces mod 2* (2021), arXiv:2004.12350, bounds the dimension of the target of regular and skew maps
on `ℝ^d` in terms of the numbers

* `RegularMaps.regularBound d k = (d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k`,
* `RegularMaps.skewBound d l = (d - 2e - 1) (l - α(l)) + (d + 1) l`.

This file contains the inequalities between these numbers and the bounds in Theorems 5.14, 5.18 and
5.22 there (Corollaries 6.17, 6.18 and 6.19). They are written without subtractions that could be
truncated: `(k - ε(k)) / 2` is the natural number `k / 2`, and `2^γ(d)` is `2^(Nat.log 2 d + 1)`.
-/

@[expose] public section

namespace TopComb.RegularMaps

/-- The number `(d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k`, where `d = 2^t + e` with
`0 ≤ e < 2^t`. -/
def regularBound (d k : ℕ) : ℕ :=
  (2 ^ Nat.log 2 d - 1) * (k - (Nat.digits 2 k).sum) +
    (d - 2 ^ Nat.log 2 d) * ((Nat.digits 2 k).sum - k % 2) + k

/-- The number `(d - 2e - 1) (l - α(l)) + (d + 1) l`, where `d = 2^t + e` with `0 ≤ e < 2^t`; note
that `d - 2e - 1 = 2^{t+1} - d - 1`. -/
def skewBound (d l : ℕ) : ℕ :=
  (2 ^ (Nat.log 2 d + 1) - d - 1) * (l - (Nat.digits 2 l).sum) + (d + 1) * l

theorem log_two_pow_add {t e : ℕ} (he : e < 2 ^ t) : Nat.log 2 (2 ^ t + e) = t :=
  Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)

theorem regularBound_eq {d t e : ℕ} (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (k : ℕ) :
    regularBound d k = (d - e - 1) * (k - (Nat.digits 2 k).sum) +
      e * ((Nat.digits 2 k).sum - k % 2) + k := by
  subst hd
  rw [regularBound, log_two_pow_add he, Nat.add_sub_cancel, Nat.add_sub_cancel_left]

theorem skewBound_eq {d t e : ℕ} (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (l : ℕ) :
    skewBound d l = (d - 2 * e - 1) * (l - (Nat.digits 2 l).sum) + (d + 1) * l := by
  subst hd
  rw [skewBound, log_two_pow_add he, pow_succ,
    show 2 ^ t * 2 - (2 ^ t + e) - 1 = 2 ^ t + e - 2 * e - 1 by omega]

/-- Every `d ≥ 1` has the form `2^t + e` with `e < 2^t` and `t = Nat.log 2 d`. -/
theorem exists_eq_two_pow_add {d : ℕ} (hd : 1 ≤ d) :
    ∃ e, d = 2 ^ Nat.log 2 d + e ∧ e < 2 ^ Nat.log 2 d := by
  have h1 := Nat.pow_log_le_self 2 (show d ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self one_lt_two d
  rw [pow_succ] at h2
  exact ⟨d - 2 ^ Nat.log 2 d, by omega, by omega⟩

/-- Write `k = 2 (a + u) + ε` with `ε = ε(k)` and `a = α(k) - ε`, the number of ones in the binary
expansion of `(k - ε) / 2`. -/
theorem exists_digits_eq (k : ℕ) : ∃ a u : ℕ, k = 2 * (a + u) + k % 2 ∧
    (Nat.digits 2 k).sum = a + k % 2 ∧ k / 2 = a + u := by
  have h : ∀ n : ℕ, (Nat.digits 2 n).sum ≤ n := fun n => Nat.digit_sum_le 2 n
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, 0, by simp⟩
  · refine ⟨(Nat.digits 2 (k / 2)).sum, k / 2 - (Nat.digits 2 (k / 2)).sum, ?_, ?_, ?_⟩
    · have := h (k / 2)
      omega
    · rw [Nat.digits_def' one_lt_two hk, List.sum_cons, add_comm]
    · have := h (k / 2)
      omega

/-! ### Regular maps -/

/-- Theorem 5.14 (1): `d (k - α(k)) + α(k)` for `d` a power of `2`. -/
theorem regularBound_two_pow (t k : ℕ) :
    regularBound (2 ^ t) k =
      2 ^ t * (k - (Nat.digits 2 k).sum) + (Nat.digits 2 k).sum := by
  have h := Nat.digit_sum_le 2 k
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := t))
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
  rw [regularBound, Nat.log_pow one_lt_two, Nat.sub_self, zero_mul, add_zero, hp,
    Nat.add_sub_cancel, show k - (Nat.digits 2 k).sum = b by omega]
  nlinarith

/-- Theorem 5.14 (2): `(d - 1) (k - ε(k)) / 2 + k`, for all `d ≥ 1`. -/
theorem half_le_regularBound {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (d - 1) * (k / 2) + k ≤ regularBound d k := by
  obtain ⟨e, h1, h2⟩ := exists_eq_two_pow_add hd
  obtain ⟨a, u, h3, h4, h5⟩ := exists_digits_eq k
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt h2
  rw [regularBound_eq h1 h2, h4, h5, show k - (a + k % 2) = a + 2 * u by omega,
    Nat.add_sub_cancel, show d - 1 = 2 * e + q by omega, show d - e - 1 = e + q by omega]
  nlinarith [Nat.zero_le (q * u)]

/-- Theorem 5.14 (3): `d (k - ε(k)) / 2 + k - α(k) + ε(k)` for `d` even and not a power of `2`. -/
theorem even_le_regularBound {d : ℕ} (hd : Even d) (hd' : ∀ t, d ≠ 2 ^ t) (k : ℕ) :
    d * (k / 2) + k + k % 2 ≤ regularBound d k + (Nat.digits 2 k).sum := by
  rcases Nat.eq_zero_or_pos d with rfl | h0
  · obtain ⟨a, u, h3, h4, h5⟩ := exists_digits_eq k
    rw [regularBound, h4]
    omega
  obtain ⟨e, h1, h2⟩ := exists_eq_two_pow_add h0
  obtain ⟨a, u, h3, h4, h5⟩ := exists_digits_eq k
  have he : e ≠ 0 := fun h => hd' (Nat.log 2 d) (by rw [h] at h1; exact h1)
  have ht : Nat.log 2 d ≠ 0 := fun h => by rw [h] at h2; omega
  -- `e` is even, so `e + 2 ≤ 2^t`
  have h6 : Even (2 ^ Nat.log 2 d) := (Nat.even_pow.2 ⟨even_two, ht⟩)
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ Nat.log 2 d = e + 2 + q := by
    obtain ⟨x, hx⟩ := hd
    obtain ⟨y, hy⟩ := h6
    exact Nat.exists_eq_add_of_le (by omega)
  rw [regularBound_eq h1 h2, h4, h5, show k - (a + k % 2) = a + 2 * u by omega,
    Nat.add_sub_cancel, show d - e - 1 = e + 1 + q by omega, show d = 2 * e + 2 + q by omega]
  nlinarith [Nat.zero_le (q * u)]

/-! ### Skew maps -/

/-- Theorem 5.18 (3) and, for `d = 2`, (1): `2dl - (d - 1) α(l)` for `d` a power of `2`. -/
theorem skewBound_two_pow (t l : ℕ) :
    skewBound (2 ^ t) l + (2 ^ t - 1) * (Nat.digits 2 l).sum = 2 * 2 ^ t * l := by
  have h := Nat.digit_sum_le 2 l
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := t))
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
  rw [skewBound, Nat.log_pow one_lt_two, pow_succ, hp,
    show l - (Nat.digits 2 l).sum = b by omega, show (p + 1) * 2 - (p + 1) - 1 = p by omega,
    Nat.add_sub_cancel]
  nlinarith

/-- For `d` a power of `2` the coefficient `2^γ(d) - d - 1` is `d - 1`. -/
theorem skewBound_two_pow' (t l : ℕ) :
    skewBound (2 ^ t) l =
      (2 ^ t - 1) * (l - (Nat.digits 2 l).sum) + (2 ^ t + 1) * l := by
  rw [skewBound, Nat.log_pow one_lt_two, pow_succ, show 2 ^ t * 2 - 2 ^ t - 1 = 2 ^ t - 1 by omega]

/-- Theorem 5.18 (2): `2^γ(d) + d + 1` for `l = 2`. -/
theorem skewBound_two (d : ℕ) :
    skewBound d 2 = 2 ^ (Nat.log 2 d + 1) + d + 1 := by
  have h := Nat.lt_pow_succ_log_self one_lt_two d
  have h1 : (Nat.digits 2 2).sum = 1 := by norm_num
  rw [skewBound, h1]
  omega

/-- Theorem 5.18 (5): `(2^γ(d) - d - 1) (l - ε(l)) / 2 + (d + 1) l`, for all `d`. -/
theorem half_le_skewBound (d l : ℕ) :
    (2 ^ (Nat.log 2 d + 1) - d - 1) * (l / 2) + (d + 1) * l ≤ skewBound d l := by
  obtain ⟨a, u, h3, h4, h5⟩ := exists_digits_eq l
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

/-- Theorem 5.18 (6): if `2^γ(d) - d - 1 = 2^a z` with `z ≥ 1`, then
`(2^γ(d) - d - 1 + 2^a) (l - ε(l)) / 2 - 2^a α(l) + (d + 1) l` is at most `skewBound d l`. -/
theorem half_add_le_skewBound {d a z : ℕ} (hz : 1 ≤ z)
    (h : 2 ^ (Nat.log 2 d + 1) - d - 1 = 2 ^ a * z) (l : ℕ) :
    (2 ^ (Nat.log 2 d + 1) - d - 1 + 2 ^ a) * (l / 2) + (d + 1) * l ≤
      skewBound d l + 2 ^ a * (Nat.digits 2 l).sum := by
  obtain ⟨b, u, h3, h4, h5⟩ := exists_digits_eq l
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hz
  rw [skewBound, h, h4, h5, show l - (b + l % 2) = b + 2 * u by omega]
  have h6 : (2 ^ a * (1 + y) + 2 ^ a) * (b + u) ≤
      2 ^ a * (1 + y) * (b + 2 * u) + 2 ^ a * (b + l % 2) := by
    nlinarith [Nat.zero_le (2 ^ a * y * u), Nat.zero_le (2 ^ a * (l % 2))]
  omega

end TopComb.RegularMaps
