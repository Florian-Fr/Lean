module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Tactic.LinearCombination

/-!
# Binomial coefficients modulo two

Two facts on binomial coefficients modulo two, which are used with Steenrod squares on the
cohomology of a space with an involution:

* `CechBorel.choose_add_two_pow`: `C(M + q, i) = C(M, i) + C(M, i - q)` modulo two for a power `q`
  of two;
* `CechBorel.first_binomial_sum`: the first index `k` for which
  `C(N, i) + C(N + r, i) + ε C(N + r, i - r)` is odd is the largest power of two that divides `r`,
  or it is `2 r`, and then `ε = 1`;
* `CechBorel.degrees_of_binomial_sum`: the consequence for the degrees `n`, `m` and `q` in
  Theorem VII.8.2.

They replace the discussion of dyadic expansions in the proofs of Theorems VII.8.2 and VII.11.1 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), pp. 413, 426.
-/

@[expose] public section

namespace TopComb.CechBorel

open Polynomial

/-- For `r = 2ᵛ s` with `s` odd, `(1 + X)ʳ = 1 + X^(2ᵛ) h` modulo two, where `h` has the constant
term one. -/
theorem exists_one_add_X_pow (v s : ℕ) (hs : Odd s) : ∃ h : (ZMod 2)[X], h.coeff 0 = 1 ∧
    (1 + X : (ZMod 2)[X]) ^ (2 ^ v * s) = 1 + X ^ 2 ^ v * h := by
  have h1 : ∀ s : ℕ, ∃ h : (ZMod 2)[X], h.coeff 0 = s ∧
      (1 + X : (ZMod 2)[X]) ^ (2 ^ v * s) = 1 + X ^ 2 ^ v * h := by
    intro s
    induction s with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ s ih =>
      obtain ⟨h, h0, h1⟩ := ih
      refine ⟨h + 1 + X ^ 2 ^ v * h, ?_, ?_⟩
      · rw [coeff_add, coeff_add, h0, mul_coeff_zero, coeff_X_pow, coeff_one,
          ite_eq_left rfl, ite_eq_right (pow_pos two_pos v).ne, zero_mul, add_zero, Nat.cast_succ]
      · rw [mul_add, mul_one, pow_add, h1, add_pow_char_pow, one_pow]
        ring
  obtain ⟨h, h0, h1⟩ := h1 s
  exact ⟨h, h0.trans ((ZMod.natCast_eq_one_iff_odd).2 hs), h1⟩

/-- **`C(M + q, i) = C(M, i) + C(M, i - q)` modulo two** for a power `q` of two, where the last term
is present for `q ≤ i` only. -/
theorem choose_add_two_pow {q v : ℕ} (hq : q = 2 ^ v) (M i : ℕ) :
    ((M + q).choose i : ZMod 2) =
      M.choose i + if q ≤ i then (M.choose (i - q) : ZMod 2) else 0 := by
  have h : (1 + X : (ZMod 2)[X]) ^ (M + q) = (1 + X) ^ M + (1 + X) ^ M * X ^ q := by
    rw [pow_add, hq, add_pow_char_pow, one_pow, mul_add, mul_one]
  have h' := congrArg (fun P : (ZMod 2)[X] => P.coeff i) h
  simp only [coeff_add, coeff_mul_X_pow', coeff_one_add_X_pow] at h'
  exact h'

/-- **The first odd binomial sum**: let `r > 0` and `ε ∈ ℤ₂`, and let `k` be the first index for
which `C(N, k) + C(N + r, k) + ε C(N + r, k - r)` is odd, the last term being present for `r ≤ k`
only. Then `k` is the largest power of two that divides `r`, or `ε = 1` and `k = 2 r`. -/
theorem first_binomial_sum {N r k : ℕ} (hr : 0 < r) {ε : ZMod 2} {f : ℕ → ZMod 2}
    (hf : ∀ i, f i = N.choose i + (N + r).choose i +
      if r ≤ i then ε * ((N + r).choose (i - r) : ZMod 2) else 0)
    (h0 : ∀ i, 0 < i → i < k → f i = 0) (hk : f k ≠ 0) :
    (∃ i, r = k + 2 * k * i) ∨ ε = 1 ∧ k = 2 * r := by
  obtain ⟨v, s, hs, hrs⟩ := Nat.exists_eq_two_pow_mul_odd hr.ne'
  obtain ⟨h, hh, he⟩ := exists_one_add_X_pow v s hs
  rw [← hrs] at he
  -- the generating function
  have key : ∀ (d : ℕ) (P : (ZMod 2)[X]), P.coeff 0 = 1 →
      (1 + X : (ZMod 2)[X]) ^ N + (1 + X) ^ (N + r) + C ε * (1 + X) ^ (N + r) * X ^ r =
        P * X ^ d → k = d := by
    intro d P hP hd
    have hc : ∀ i, f i = if d ≤ i then P.coeff (i - d) else 0 := fun i => by
      have := congrArg (fun P : (ZMod 2)[X] => P.coeff i) hd
      simp only [coeff_add, coeff_mul_X_pow', coeff_C_mul, coeff_one_add_X_pow] at this
      rw [hf, this]
    have hf0 : f 0 = 0 := by
      rw [hf, ite_eq_right (by omega), Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one,
        add_zero, CharTwo.add_self_eq_zero]
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [hc, ite_eq_left le_rfl, hP] at hf0
      exact one_ne_zero hf0
    rcases lt_trichotomy k d with h | h | h
    · exact absurd ((hc k).trans (ite_eq_right (by omega))) hk
    · exact h
    · have := h0 d (Nat.pos_of_ne_zero hd0) h
      rw [hc, ite_eq_left le_rfl, Nat.sub_self, hP] at this
      exact absurd this one_ne_zero
  have hN : ((1 + X : (ZMod 2)[X]) ^ N).coeff 0 = 1 := by
    rw [coeff_one_add_X_pow, Nat.choose_zero_right, Nat.cast_one]
  have two : ∀ x : (ZMod 2)[X], x + x = 0 := CharTwo.add_self_eq_zero
  have hpos : 0 < 2 ^ v := pow_pos two_pos v
  have hodd : k = 2 ^ v → ∃ i, r = k + 2 * k * i := by
    rintro rfl
    obtain ⟨i, rfl⟩ := hs
    exact ⟨i, by rw [hrs]; ring⟩
  have hε : ε = 0 ∨ ε = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) ε
  rcases hε with rfl | rfl
  · refine Or.inl (hodd (key (2 ^ v) ((1 + X) ^ N * h)
      (by rw [mul_coeff_zero, hN, hh, one_mul]) ?_))
    rw [pow_add, he, C_0]
    linear_combination two ((1 + X : (ZMod 2)[X]) ^ N)
  · obtain ⟨j, rfl⟩ := hs
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine Or.inr ⟨rfl, key (2 * r) ((1 + X) ^ N) hN ?_⟩
      have e : (1 + X : (ZMod 2)[X]) ^ r = 1 + X ^ r := by
        rw [hrs, Nat.mul_zero, Nat.zero_add, Nat.mul_one, add_pow_char_pow, one_pow]
      rw [pow_add, e, C_1]
      linear_combination two ((1 + X : (ZMod 2)[X]) ^ N) + two ((1 + X : (ZMod 2)[X]) ^ N * X ^ r)
    · refine Or.inl (hodd (key (2 ^ v)
        ((1 + X) ^ N * (h + (1 + X ^ 2 ^ v * h) * X ^ (2 ^ v * (2 * j)))) ?_ ?_))
      · rw [mul_coeff_zero, hN, coeff_add, hh, mul_coeff_zero, coeff_X_pow, ite_eq_right, mul_zero,
          add_zero, one_mul]
        exact (Nat.mul_pos hpos (by omega)).ne
      · have e : (X : (ZMod 2)[X]) ^ r = X ^ (2 ^ v * (2 * j)) * X ^ 2 ^ v := by
          rw [← pow_add, hrs, Nat.mul_add, Nat.mul_one]
        rw [pow_add, he, C_1, e]
        linear_combination two ((1 + X : (ZMod 2)[X]) ^ N)

/-- **The binomial coefficients in Theorem VII.8.2**: let `0 < q ≤ n < m`, `D, c ∈ ℤ₂`, with
`2 q ≤ m` if `D ≠ 0`, and let `D C(m - 2q, i) + C(m - q, i - q) + D C(m - q, i)`, the second term
being present for `q ≤ i` only, be zero for `0 < i < n` and `c` for `i = n`. If `c = 0`, then
`n < 2 q ≤ m`; otherwise `n = q` or `n = 2 q`. -/
theorem degrees_of_binomial_sum {n m q : ℕ} (hq : 0 < q) (hqn : q ≤ n) {D c : ZMod 2}
    (hD : D ≠ 0 → 2 * q ≤ m)
    (h : ∀ i, 0 < i → i ≤ n → D * (m - 2 * q).choose i + (if q ≤ i then
      ((m - q).choose (i - q) : ZMod 2) else 0) + D * (m - q).choose i = if i = n then c else 0) :
    (c = 0 → n < 2 * q ∧ 2 * q ≤ m) ∧ (c ≠ 0 → n = q ∨ n = 2 * q) := by
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  -- unless `n = q` and `c ≠ 0`, the coefficient `D` is not zero
  have hD1 : (n = q → c = 0) → D = 1 := fun hc => h01 D fun hD0 => by
    have h₁ := h q hq hqn
    rw [ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, hD0, zero_mul,
      zero_mul, zero_add, add_zero] at h₁
    split_ifs at h₁ with hn
    · exact one_ne_zero (h₁.trans (hc hn.symm))
    · exact one_ne_zero h₁
  let f : ℕ → ZMod 2 := fun i => (m - 2 * q).choose i + ((m - 2 * q) + q).choose i +
    if q ≤ i then 1 * (((m - 2 * q) + q).choose (i - q) : ZMod 2) else 0
  have hf : D = 1 → ∀ i, 0 < i → i ≤ n → f i = if i = n then c else 0 := fun h1 i hi hin => by
    have h₂ := hD (h1 ▸ one_ne_zero)
    have h₃ : m - 2 * q + q = m - q := by omega
    rw [← h i hi hin, h1]
    simp only [f, h₃, one_mul]
    ring
  constructor
  · rintro rfl
    have h1 := hD1 fun _ => rfl
    refine ⟨?_, hD (h1 ▸ one_ne_zero)⟩
    by_contra hn
    have h0 : ∀ i, 0 < i → i ≤ n → f i = 0 := fun i hi hin =>
      (hf h1 i hi hin).trans (ite_self _)
    have hex : ∃ i, 0 < i ∧ f i ≠ 0 := by
      refine ⟨m - 2 * q + q + q, by omega, ?_⟩
      simp only [f]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel, Nat.choose_self]
      simp
    classical
    obtain ⟨hk, hfk⟩ := Nat.find_spec hex
    have hmin : ∀ i, 0 < i → i < Nat.find hex → f i = 0 := fun i hi hik => by
      by_contra hne
      exact Nat.find_min hex hik ⟨hi, hne⟩
    refine hfk (h0 _ hk ?_)
    rcases first_binomial_sum hq (fun i => rfl) hmin hfk with ⟨i, hi⟩ | ⟨-, hi⟩
    · have : Nat.find hex ≤ q := hi ▸ Nat.le_add_right _ _
      omega
    · omega
  · intro hc
    by_cases hnq : n = q
    · exact Or.inl hnq
    have h1 := hD1 fun h => absurd h hnq
    have hfn : f n ≠ 0 := by
      rwa [hf h1 n (by omega) le_rfl, ite_eq_left rfl]
    rcases first_binomial_sum hq (fun i => rfl) (fun i hi hin =>
      (hf h1 i hi hin.le).trans (ite_eq_right hin.ne)) hfn with ⟨i, hi⟩ | ⟨-, hi⟩
    · have : n ≤ q := hi ▸ Nat.le_add_right _ _
      omega
    · exact Or.inr hi

end TopComb.CechBorel
