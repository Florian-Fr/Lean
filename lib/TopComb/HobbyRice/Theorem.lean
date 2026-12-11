module

public import TopComb.HobbyRice.StepIntegral
public import TopComb.HobbyRice.SignChanges
public import TopComb.HobbyRice.SignPrefix
public import TopComb.HobbyRice.Cuts
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

/-!
# The Hobby–Rice theorem

A signed finite partition is realized by a measurable function with values
`1` and `-1`. Its sign changes are recorded by a bounded monotone natural
counter. Repeated cut points cause no difficulty: all transitions at the same
cut are crossed together, and the integral only depends on the open cells.

Main results: `hobby_rice_counter`, `hobby_rice` (the monotone-counter form) and
`hobby_rice_sign` (a measurable `±1` function with at most `n` sign changes), from the
signed-partition form `exists_signed_integral_partition` (`HobbyRice/Cuts.lean`).

From the formalization of arXiv:1906.04417 (`papers/1906.04417`), Theorem 1.1.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace TopComb

namespace HobbyRice

/-- Number of adjacent changes of sign at partition cuts strictly before `x`.
The strict inequality fixes a left-continuous representative at every cut. -/
def partitionSignChanges {n : ℕ} (c : Fin (n + 2) → ℝ)
    (a : Fin (n + 1) → ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    c i.succ.castSucc < x ∧ a i.castSucc ≠ a i.succ)).card

theorem monotone_partitionSignChanges {n : ℕ} (c : Fin (n + 2) → ℝ)
    (a : Fin (n + 1) → ℝ) : Monotone (partitionSignChanges c a) := by
  intro x y hxy
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1.trans_le hxy, hi.2⟩

theorem partitionSignChanges_le {n : ℕ} (c : Fin (n + 2) → ℝ)
    (a : Fin (n + 1) → ℝ) (x : ℝ) : partitionSignChanges c a x ≤ n := by
  unfold partitionSignChanges
  calc
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

theorem partition_cut_lt_iff {n : ℕ} (c : Fin (n + 2) → ℝ) (hc : Monotone c)
    (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Ioo (c i.castSucc) (c i.succ))
    (j : Fin n) : c j.succ.castSucc < x ↔ j.val < i.val := by
  constructor
  · intro hj
    by_contra hji
    have hle : i.succ ≤ j.succ.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    exact (not_lt_of_ge (hc hle)) (hj.trans hx.2)
  · intro hji
    have hle : j.succ.castSucc ≤ i.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    exact (hc hle).trans_lt hx.1

/-- Inside an open partition cell, exactly the preceding transitions have
been crossed. Empty cells impose no condition. -/
theorem partitionSignChanges_eq_prefix {n : ℕ} (c : Fin (n + 2) → ℝ)
    (hc : Monotone c) (a : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Ioo (c i.castSucc) (c i.succ)) :
    partitionSignChanges c a x = signPrefixChanges a i := by
  unfold partitionSignChanges signPrefixChanges
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    partition_cut_lt_iff c hc i hx j]

/-- Normalize the first sign to `1`. Multiplication by this one global sign
preserves every vanishing integral and requires no extra sign change. -/
theorem pow_partitionSignChanges_eq {n : ℕ} (c : Fin (n + 2) → ℝ)
    (hc : Monotone c) (a : Fin (n + 1) → ℝ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (i : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Ioo (c i.castSucc) (c i.succ)) :
    (-1 : ℝ) ^ partitionSignChanges c a x = a 0 * a i := by
  rw [partitionSignChanges_eq_prefix c hc a i hx]
  have hsq : a 0 * a 0 = 1 := by
    rcases ha 0 with h | h <;> simp [h]
  rw [sign_eq_zero_mul_pow_prefix a ha i, ← mul_assoc, hsq, one_mul]

end HobbyRice

open HobbyRice

/-- A global counter version of Hobby–Rice. Besides annihilation, the
statement records integrability of every product with the sign function. -/
theorem hobby_rice_counter (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ g : ℝ → ℕ, Monotone g ∧ (∀ x, g x ≤ n) ∧
      ∀ j, IntervalIntegrable (fun x => f j x * (-1) ^ g x) volume 0 1 ∧
        (∫ x in (0 : ℝ)..1, f j x * (-1) ^ g x) = 0 := by
  obtain ⟨c, hc, hc0, hc1, a, ha, hzero⟩ :=
    exists_signed_integral_partition n f hf
  refine ⟨partitionSignChanges c a, monotone_partitionSignChanges c a,
    partitionSignChanges_le c a, ?_⟩
  intro j
  obtain ⟨hint, heq⟩ := integral_mul_eq_sum_of_eqOn_partition c hc hc0 hc1
    (fun i => a 0 * a i) (fun x => (-1 : ℝ) ^ partitionSignChanges c a x)
    (fun i _ hx => pow_partitionSignChanges_eq c hc a ha i hx) (hf j)
  refine ⟨hint, heq.trans ?_⟩
  calc
    (∑ i : Fin (n + 1), (a 0 * a i) *
        ∫ x in c i.castSucc..c i.succ, f j x) =
        a 0 * ∑ i : Fin (n + 1), a i *
          ∫ x in c i.castSucc..c i.succ, f j x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_assoc _ _ _
    _ = 0 := by rw [hzero j, mul_zero]

/-- The Hobby–Rice theorem ([arXiv:1906.04417, Theorem 1.1]), with at most `n` sign changes encoded
by a monotone counter bounded by `n` on the unit interval. This includes the
empty family `n = 0`. -/
theorem hobby_rice (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ g : ℝ → ℕ, MonotoneOn g (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, g x ≤ n) ∧
      ∀ j, ∫ x in (0 : ℝ)..1, f j x * (-1) ^ g x = 0 := by
  obtain ⟨g, hg, hbound, hzero⟩ := hobby_rice_counter n f hf
  exact ⟨g, hg.monotoneOn _, fun x _ => hbound x, fun j => (hzero j).2⟩

/-- A literal sign-function formulation: a measurable function taking only
the values `1` and `-1`, with at most `n` changes of sign, annihilates the
given real integrable family. The sign-change bound concerns all sample
points, including partition cut points. -/
theorem hobby_rice_sign (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ x, h x = 1 ∨ h x = -1) ∧
      AtMostSignChanges h n ∧
      ∀ j, IntervalIntegrable (fun x => f j x * h x) volume 0 1 ∧
        (∫ x in (0 : ℝ)..1, f j x * h x) = 0 := by
  obtain ⟨g, hg, hbound, hzero⟩ := hobby_rice_counter n f hf
  refine ⟨fun x => (-1 : ℝ) ^ g x, ?_, ?_, ?_, hzero⟩
  · exact (measurable_of_countable (fun k : ℕ => (-1 : ℝ) ^ k)).comp hg.measurable
  · intro x
    exact neg_one_pow_eq_or ℝ (g x)
  · exact atMostSignChanges_neg_one_pow (hg.monotoneOn _) (fun x _ => hbound x)

end TopComb
