module

public import TopComb.Combinatorics.Dickson

@[expose] public section

/-!
# The parity lemma of Mani-Levitska, Vrećica and Živaljević

Write `j = 2^t + r` with `0 ≤ r < 2^t` and `d = 2^{t+k-1} + r`. The bound
`Δ(2^t + r, k) ≤ 2^{t+k-1} + r` for mass partitions by `k` hyperplanes (P. Mani-Levitska,
S. Vrećica, R. Živaljević, *Topology and Combinatorics of Partitions of Masses by Hyperplanes*,
arXiv:math/0310377; Theorem 3.2 of arXiv:1502.02975) rests on the statement that
`D_k^j = (nonzeroForms k)^j` has a monomial with odd coefficient whose exponents are all at most
`d` (`AdmissibleOdd k j d`). This file proves it for all `k`, `t` and `r < 2^t`
(`admissibleOdd_mlvz`).

The proof splits off the first variable: `D_{k+1} = D_k(u₁, …, u_k) · L_k(u₀)`
(`Dickson.finSuccEquiv_nonzeroForms`). The coefficient of `u₀^{2^{t+k}+r}` in `L_k^{2^t+r}` is
`D_k^r` (`Dickson.coeff_linForms_pow`, by induction over the binary digits of `r`), so the
coefficient of `u₀^{2^{t+k}+r}` in `D_{k+1}^{2^t+r}` is `D_k^{2^t + 2r}`. An odd monomial of
`D_k^{2^t + 2r}` with exponents at most `2^{t+k} + r` then gives one of `D_{k+1}^{2^t+r}`
(`admissibleOdd_succ`); writing `2^t + 2r = 2^{t'} + r'` with `r' < 2^{t'}` makes this a
recursion on `k`.

The witness is the monomial the recursion produces; its exponent of `u₀` is `d`. For `k = 3`,
`t = r = 1` (`j = 3`, `d = 9`) it is `u₀⁹u₁⁸u₂⁴`, with coefficient `135` over `ℤ`.
-/

noncomputable section

open Finset

namespace TopComb.Dickson

/-- `D_k^j` has a monomial with odd coefficient whose exponents are all at most `d`. -/
def AdmissibleOdd (k j d : ℕ) : Prop :=
  ∃ a : Fin k →₀ ℕ, (∀ i, a i ≤ d) ∧ (nonzeroForms k ^ j).coeff a = 1

theorem AdmissibleOdd.mono {k j d d' : ℕ} (h : AdmissibleOdd k j d) (hd : d ≤ d') :
    AdmissibleOdd k j d' :=
  let ⟨a, ha, hc⟩ := h
  ⟨a, fun i => (ha i).trans hd, hc⟩

theorem admissibleOdd_zero (j d : ℕ) : AdmissibleOdd 0 j d :=
  ⟨0, fun i => i.elim0, by simp [nonzeroForms_zero]⟩

/-- **One step of the recursion.** For `r < 2^t`, an odd monomial of `D_k^{2^t+2r}` with
exponents at most `d' ≤ 2^{t+k} + r` gives an odd monomial of `D_{k+1}^{2^t+r}` with exponents at
most `2^{t+k} + r` (and first exponent equal to it). -/
theorem admissibleOdd_succ {k t r d' : ℕ} (hr : r < 2 ^ t)
    (h : AdmissibleOdd k (2 ^ t + 2 * r) d') (hd : d' ≤ 2 ^ (t + k) + r) :
    AdmissibleOdd (k+1) (2 ^ t + r) (2 ^ (t + k) + r) := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨Finsupp.cons (2 ^ (t + k) + r) a, fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using (ha i).trans hd
  · rw [← MvPolynomial.finSuccEquiv_coeff_coeff, map_pow, finSuccEquiv_nonzeroForms, mul_pow,
      ← Polynomial.C_pow, Polynomial.coeff_C_mul, coeff_linForms_pow hr, ← pow_add,
      show (2 ^ t + r + r : ℕ) = 2 ^ t + 2 * r by ring, hc]

/-- **The parity lemma of Mani-Levitska, Vrećica and Živaljević.** For `r < 2^t`, the
polynomial `D_k^{2^t+r}`, `D_k` the product of all nonzero linear forms in `k` variables over
`𝔽₂`, has a monomial with odd coefficient whose exponents are all at most `2^{t+k-1} + r`. This
is the algebraic statement behind the bound `Δ(2^t + r, k) ≤ 2^{t+k-1} + r` of
arXiv:math/0310377 (Theorem 3.2 of arXiv:1502.02975). -/
theorem admissibleOdd_mlvz {k t r : ℕ} (hr : r < 2 ^ t) :
    AdmissibleOdd k (2 ^ t + r) (2 ^ (t + k - 1) + r) := by
  induction k generalizing t r with
  | zero => exact admissibleOdd_zero _ _
  | succ k ih =>
    rw [show t + (k + 1) - 1 = t + k by omega]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact admissibleOdd_succ hr (admissibleOdd_zero _ 0) (Nat.zero_le _)
    have hle : 2 ^ t ≤ 2 ^ (t + k - 1) := Nat.pow_le_pow_right two_pos (by omega)
    have hsplit : 2 ^ (t + k) = 2 * 2 ^ (t + k - 1) := by
      rw [← pow_succ']; congr 1; omega
    by_cases h2r : 2 * r < 2 ^ t
    · exact admissibleOdd_succ hr (ih h2r) (by omega)
    · -- `2^t + 2r = 2^{t+1} + (2r - 2^t)` with `2r - 2^t < 2^{t+1}`.
      have h' := ih (t := t + 1) (r := 2 * r - 2 ^ t) (by rw [pow_succ]; omega)
      rw [show 2 ^ (t + 1) + (2 * r - 2 ^ t) = 2 ^ t + 2 * r by rw [pow_succ]; omega] at h'
      refine admissibleOdd_succ hr h' ?_
      rw [show t + 1 + k - 1 = t + k by omega]
      omega

/-- The parity lemma for `j` a power of two: `D_k^{2^t}` has an odd monomial with exponents at
most `2^{t+k-1}`. -/
theorem admissibleOdd_two_pow (k t : ℕ) : AdmissibleOdd k (2 ^ t) (2 ^ (t + k - 1)) := by
  simpa using admissibleOdd_mlvz (k := k) (Nat.two_pow_pos t)

/-- The parity lemma for two variables: `D_2^{2^t+r}` has an odd monomial with exponents at most
`2^{t+1} + r`, for every `r < 2^t`. -/
theorem admissibleOdd_two {t r : ℕ} (hr : r < 2 ^ t) :
    AdmissibleOdd 2 (2 ^ t + r) (2 ^ (t + 1) + r) := by
  simpa using admissibleOdd_mlvz (k := 2) hr

end TopComb.Dickson
