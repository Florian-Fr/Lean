module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering finite signs from their changes

The number of transitions before a piece determines its sign relative to
the first piece. The initial sign can therefore be normalized to `1` by
multiplying the whole sign function by a single constant sign.

From the formalization of arXiv:1906.04417 (`papers/1906.04417`), Theorem 1.1.
-/

noncomputable section

open scoped Classical

namespace TopComb.HobbyRice

/-- The number of sign changes strictly before piece `i`. -/
def signPrefixChanges {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ a j.castSucc ≠ a j.succ)).card

@[simp] theorem signPrefixChanges_zero {n : ℕ} (a : Fin (n + 1) → ℝ) :
    signPrefixChanges a 0 = 0 := by
  simp [signPrefixChanges]

/-- One transition is added precisely when the two consecutive signs differ. -/
theorem signPrefixChanges_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin n) :
    signPrefixChanges a i.succ = signPrefixChanges a i.castSucc +
      if a i.castSucc = a i.succ then 0 else 1 := by
  change (Finset.univ.filter (fun j : Fin n =>
      j.val < i.val + 1 ∧ a j.castSucc ≠ a j.succ)).card =
    (Finset.univ.filter (fun j : Fin n =>
      j.val < i.val ∧ a j.castSucc ≠ a j.succ)).card +
        if a i.castSucc = a i.succ then 0 else 1
  by_cases hi : a i.castSucc = a i.succ
  · simp only [ite_eq_left hi, Nat.add_zero]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hne⟩
      have hji : j ≠ i := fun he => by subst j; exact hne hi
      have hjv : j.val ≠ i.val := fun he => hji (Fin.ext he)
      exact ⟨by omega, hne⟩
    · rintro ⟨hj, hne⟩
      exact ⟨by omega, hne⟩
  · rw [ite_eq_right hi]
    have hfilter :
        Finset.univ.filter (fun j : Fin n => j.val < i.val + 1 ∧ a j.castSucc ≠ a j.succ) =
          insert i (Finset.univ.filter (fun j : Fin n =>
            j.val < i.val ∧ a j.castSucc ≠ a j.succ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hne⟩
        by_cases hji : j = i
        · exact Or.inl hji
        · have hjv : j.val ≠ i.val := fun he => hji (Fin.ext he)
          exact Or.inr ⟨by omega, hne⟩
      · rintro (rfl | ⟨hj, hne⟩)
        · exact ⟨Nat.lt_succ_self _, hi⟩
        · exact ⟨by omega, hne⟩
    rw [hfilter, Finset.card_insert_of_notMem]
    simp

/-- A sequence of signs is recovered from its initial sign and the parity of
the number of preceding changes. -/
theorem sign_eq_zero_mul_pow_prefix {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (i : Fin (n + 1)) :
    a i = a 0 * (-1 : ℝ) ^ signPrefixChanges a i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
      rw [signPrefixChanges_succ]
      by_cases hi : a i.castSucc = a i.succ
      · simp only [ite_eq_left hi, Nat.add_zero]
        exact hi.symm.trans ih
      · rw [ite_eq_right hi, pow_succ]
        have hneg : a i.succ = -a i.castSucc := by
          rcases ha i.castSucc with h₀ | h₀
          · rcases ha i.succ with h₁ | h₁
            · exact (hi (h₀.trans h₁.symm)).elim
            · simp only [h₀, h₁]
          · rcases ha i.succ with h₁ | h₁
            · simp only [h₀, h₁, neg_neg]
            · exact (hi (h₀.trans h₁.symm)).elim
        rw [hneg, ih]
        ring

end TopComb.HobbyRice
