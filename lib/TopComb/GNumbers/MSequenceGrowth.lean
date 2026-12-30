module

public import Mathlib.Data.Sym.Card
public import TopComb.SimplicialPolytopes.Macaulay

/-!
# The growth of M-sequences

By Macaulay's theorem the terms of an M-sequence `g` satisfy `g_l = O(g_a ^ (l / a))` for `l ≥ a`.

* `TopComb.GNumbers.isMSequence_le_multichoose`: if `g_a ≤ C(x + a - 1, a)` and `a ≥ 1`, then
  `g_l ≤ C(x + l - 1, l)` for all `l ≥ a`.
* `TopComb.GNumbers.exists_pow_le_of_isMSequence`: there is a natural number `x` with
  `x ^ a ≤ 2 ^ a a! g_a` and `g_l ≤ x ^ l` for all `l ≥ a`.
-/

@[expose] public section

open TopComb.GTheorem TopComb.SimplicialPolytopes

namespace TopComb.GNumbers

variable {g : ℕ → ℕ} {a x l : ℕ}

/-- **Macaulay's theorem for a bound by a binomial coefficient.** If the term of degree `a ≥ 1` of
an M-sequence is at most the number of monomials of degree `a` in `x` variables, then the same is
true in all degrees `l ≥ a`. -/
theorem isMSequence_le_multichoose (hg : IsMSequence g) (ha : 1 ≤ a) (h : g a ≤ x.multichoose a)
    (hl : a ≤ l) : g l ≤ x.multichoose l := by
  induction l, hl using Nat.le_induction with
  | base => exact h
  | succ l hl ih =>
    obtain ⟨r, rfl⟩ : ∃ r, l = r + 1 := ⟨l - 1, by omega⟩
    refine ((isMSequence_iff.mp hg).2 (r + 1) (Nat.succ_ne_zero r)).trans
      ((pseudopower_mono _ ih).trans ?_)
    rw [Nat.multichoose_eq, Nat.multichoose_eq, pseudopower_choose]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
    · rw [show x + (r + 1) - 1 + 1 = x + (r + 1 + 1) - 1 by omega]

/-- The number of monomials of degree `l` in `x` variables is at most `x ^ l`. -/
theorem multichoose_le_pow (x l : ℕ) : x.multichoose l ≤ x ^ l := by
  rw [← Sym.card_sym_fin_eq_multichoose]
  have h : Function.Surjective fun v : List.Vector (Fin x) l => (v : Sym (Fin x) l) := by
    rintro ⟨s, hs⟩
    induction s using Quotient.inductionOn with
    | _ v => exact ⟨⟨v, hs⟩, rfl⟩
  refine (Fintype.card_le_of_surjective _ h).trans ?_
  rw [card_vector, Fintype.card_fin]

/-- The number of monomials of degree `a` in `x` variables is at least `x ^ a / a!`. -/
theorem pow_le_factorial_mul_multichoose (x a : ℕ) : x ^ a ≤ a.factorial * x.multichoose a := by
  rw [Nat.multichoose_eq, ← Nat.ascFactorial_eq_factorial_mul_choose']
  exact Nat.pow_succ_le_ascFactorial x a

/-- **The growth of M-sequences**: `g_l = O(g_a ^ (l / a))` for `l ≥ a ≥ 1`. More precisely there is
a natural number `x` with `x ^ a ≤ 2 ^ a a! g_a` and `g_l ≤ x ^ l` for all `l ≥ a`. -/
theorem exists_pow_le_of_isMSequence (hg : IsMSequence g) (ha : 1 ≤ a) :
    ∃ x : ℕ, x ^ a ≤ 2 ^ a * a.factorial * g a ∧ ∀ l, a ≤ l → g l ≤ x ^ l := by
  classical
  have hex : ∃ x : ℕ, g a ≤ x.multichoose a := by
    refine ⟨a.factorial * g a, Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos a)⟩
    exact (Nat.le_self_pow (by omega) _).trans (pow_le_factorial_mul_multichoose _ a)
  refine ⟨Nat.find hex, ?_, fun l hl =>
    (isMSequence_le_multichoose hg ha (Nat.find_spec hex) hl).trans (multichoose_le_pow _ _)⟩
  rcases h : Nat.find hex with _ | y
  · rw [zero_pow (by omega)]
    exact Nat.zero_le _
  · have h1 : y.multichoose a < g a := not_le.mp (Nat.find_min hex (h ▸ Nat.lt_succ_self y))
    have h2 := pow_le_factorial_mul_multichoose y a
    have h3 : (y + 1) ^ a ≤ 2 ^ a * (a.factorial * g a) := by
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · rw [zero_add, one_pow]
        exact Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.factorial_pos a) (by omega))
      · calc (y + 1) ^ a ≤ (2 * y) ^ a := Nat.pow_le_pow_left (by omega) a
          _ = 2 ^ a * y ^ a := mul_pow _ _ _
          _ ≤ _ := Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h1.le))
    rwa [mul_assoc]

end TopComb.GNumbers
