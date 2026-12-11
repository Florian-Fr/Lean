module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Counting sign changes on the unit interval

For a function with values in `{1, -1}`, at most `n` sign changes means that
every increasing sequence of sample points on which consecutive values differ
has at most `n` such alternations. A nondecreasing natural-valued counter bounded
by `n` certifies this property for every function of that counter.

From the formalization of arXiv:1906.04417 (`papers/1906.04417`), Theorem 1.1.
-/

namespace TopComb

open Set

/-- A finite-sample formulation of at most `n` sign changes on `[0,1]`.
For general codomains it bounds the number of changes of value. -/
def AtMostSignChanges {α : Type*} (h : ℝ → α) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), StrictMono t →
    (∀ i, t i ∈ Icc (0 : ℝ) 1) →
    (∀ i : Fin m, h (t i.castSucc) ≠ h (t i.succ)) → m ≤ n

/-- Every change in a function of a monotone counter requires a strict increase
in the counter, so a counter bounded by `n` permits at most `n` changes. -/
theorem atMostSignChanges_of_counter {α : Type*} (φ : ℕ → α) {g : ℝ → ℕ} {n : ℕ}
    (hg : MonotoneOn g (Icc (0 : ℝ) 1))
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ n) :
    AtMostSignChanges (fun x => φ (g x)) n := by
  intro m t ht hmem hchange
  let q : Fin (m + 1) → Fin (n + 1) :=
    fun i => ⟨g (t i), Nat.lt_succ_of_le (hbound _ (hmem i))⟩
  have hq : StrictMono q := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    change g (t i.castSucc) < g (t i.succ)
    have hle := hg (hmem i.castSucc) (hmem i.succ)
      (ht.monotone (Fin.castSucc_le_succ i))
    exact lt_of_le_of_ne hle (fun heq => hchange i (congrArg φ heq))
  have hcard := Fintype.card_le_of_injective q hq.injective
  simpa only [Fintype.card_fin, Nat.add_le_add_iff_right] using hcard

/-- The sign function `(-1)^g` has at most as many changes as the counter bound. -/
theorem atMostSignChanges_neg_one_pow {g : ℝ → ℕ} {n : ℕ}
    (hg : MonotoneOn g (Icc (0 : ℝ) 1))
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ n) :
    AtMostSignChanges (fun x => (-1 : ℝ) ^ g x) n :=
  atMostSignChanges_of_counter _ hg hbound

end TopComb
