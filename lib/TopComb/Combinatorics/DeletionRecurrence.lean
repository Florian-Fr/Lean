module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# A recurrence for deletion arguments

Let `f n` be the largest number of certain configurations for `n` objects, and suppose that every
configuration is determined by `k` of the objects. If one of the objects is deleted at random, then
a configuration survives with probability `(n - k) / n`. This often gives an inequality
`(n - k) / n * f n ≤ f (n - 1) + e (n - 1)` with a known term `e`. The quotients `f n / C(n, k)`
then grow in each step at most by `e (n - 1) / C(n - 1, k)`.

## Main results

* `div_choose_le_add_sum`: `f n / C(n, k) ≤ f k + ∑_{k ≤ m < n} e m / C(m, k)`.
* `exists_le_mul_pow_of_deletion_recurrence`: if the term `e` is at most `C n ^ p` with `k ≤ p`,
  then `f n ≤ C' n ^ (p + 1)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  proof of Theorem 6.4.1.
-/

@[expose] public section

open Finset
open scoped Nat

namespace TopComb

/-- **The solution of the recurrence** `(n - k) f n ≤ n (f (n - 1) + e (n - 1))`. -/
theorem div_choose_le_add_sum {k : ℕ} {f e : ℕ → ℝ}
    (h : ∀ n : ℕ, k < n → ((n : ℝ) - k) * f n ≤ n * (f (n - 1) + e (n - 1))) {n : ℕ} (hn : k ≤ n) :
    f n / n.choose k ≤ f k + ∑ m ∈ Ico k n, e m / m.choose k := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ← add_assoc]
    refine le_trans ?_ (add_le_add_left ih _)
    have h1 := h (n + 1) (by omega)
    have h2 : ((n.choose k : ℕ) : ℝ) * ((n : ℝ) + 1) = (n + 1).choose k * ((n : ℝ) + 1 - k) := by
      have h3 := Nat.choose_mul_succ_eq n k
      have h4 : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - k := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← h4]
      exact_mod_cast h3
    have h3 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
    have h4 : (0 : ℝ) < (n + 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have h5 : (0 : ℝ) < (n : ℝ) + 1 - k := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [← add_div, div_le_div_iff₀ h4 h3]
    refine le_of_mul_le_mul_right ?_ h5
    push_cast at h1
    calc f (n + 1) * n.choose k * ((n : ℝ) + 1 - k)
        = n.choose k * (((n : ℝ) + 1 - k) * f (n + 1)) := by ring
      _ ≤ n.choose k * (((n : ℝ) + 1) * (f n + e n)) := mul_le_mul_of_nonneg_left h1 h3.le
      _ = (f n + e n) * (n.choose k * ((n : ℝ) + 1)) := by ring
      _ = _ := by rw [h2]; ring

private theorem succ_pow_le_mul_choose {k m : ℕ} (h : k ≤ m) :
    ((m : ℝ) + 1) ^ k ≤ (((k + 1) ^ k * k ! : ℕ) : ℝ) * m.choose k := by
  have h1 : m + 1 ≤ (k + 1) * (m + 1 - k) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show k + j + 1 - k = j + 1 by omega]
    nlinarith [Nat.zero_le (k * j)]
  have h2 : ((m + 1 - k) ^ k : ℕ) ≤ k ! * m.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial m k
  have h3 : (m + 1) ^ k ≤ (k + 1) ^ k * k ! * m.choose k :=
    calc (m + 1) ^ k ≤ ((k + 1) * (m + 1 - k)) ^ k := Nat.pow_le_pow_left h1 k
      _ = (k + 1) ^ k * (m + 1 - k) ^ k := mul_pow _ _ _
      _ ≤ (k + 1) ^ k * (k ! * m.choose k) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact_mod_cast h3

/-- **A deletion recurrence with a polynomial additional term**: if
`(n - k) / n * f n ≤ f (n - 1) + C n ^ p` for all `n > k`, where `k ≤ p`, then
`f n ≤ C' n ^ (p + 1)` for all `n ≥ 1`. -/
theorem exists_le_mul_pow_of_deletion_recurrence {k p : ℕ} (hkp : k ≤ p) {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ n : ℕ, k < n → ((n : ℝ) - k) / n * f n ≤ f (n - 1) + C * n ^ p) :
    ∃ C', ∀ n : ℕ, 1 ≤ n → f n ≤ C' * n ^ (p + 1) := by
  set B : ℝ := (((k + 1) ^ k * k ! : ℕ) : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  set S : ℝ := ∑ i ∈ range (k + 1), |f i|
  have hS : ∀ i ≤ k, |f i| ≤ S := fun i hi =>
    single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (mem_range.2 (by omega))
  refine ⟨S + C * B, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCB : 0 ≤ C * B := mul_nonneg hC hB
  rcases lt_or_ge n k with hnk | hnk
  · have h1 : S + C * B ≤ (S + C * B) * n ^ (p + 1) :=
      le_mul_of_one_le_right (add_nonneg ((abs_nonneg _).trans (hS 0 (Nat.zero_le _))) hCB)
        (one_le_pow₀ hn1)
    linarith [le_abs_self (f n), hS n hnk.le]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hkp
  have h1 := div_choose_le_add_sum (k := k) (f := f) (e := fun m => C * ((m : ℝ) + 1) ^ (k + q))
    (fun m hm => by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le k).trans_lt hm
      have h2 := mul_le_mul_of_nonneg_left (h m hm) hm0.le
      rw [show ((m - 1 : ℕ) : ℝ) + 1 = m by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring]
      refine le_trans (le_of_eq ?_) h2
      field_simp) hnk
  -- the additional terms
  have h2 : ∀ m ∈ Ico k n, C * ((m : ℝ) + 1) ^ (k + q) / m.choose k ≤ C * B * n ^ q := by
    intro m hm
    obtain ⟨h3, h4⟩ := mem_Ico.1 hm
    have h5 : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos h3
    have h6 : ((m : ℝ) + 1) ^ q ≤ (n : ℝ) ^ q :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast h4) q
    rw [div_le_iff₀ h5, pow_add]
    calc C * (((m : ℝ) + 1) ^ k * ((m : ℝ) + 1) ^ q)
        ≤ C * ((B * m.choose k) * (n : ℝ) ^ q) := by
          gcongr
          exact succ_pow_le_mul_choose h3
      _ = _ := by ring
  have h3 : ∑ m ∈ Ico k n, C * ((m : ℝ) + 1) ^ (k + q) / m.choose k ≤ C * B * n ^ (q + 1) := by
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h4 : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
    calc ((n - k : ℕ) : ℝ) * (C * B * n ^ q) ≤ n * (C * B * n ^ q) := by gcongr
      _ = _ := by ring
  have h4 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hnk
  have h5 : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  have h6 : f n / n.choose k ≤ (S + C * B) * n ^ (q + 1) := by
    have h7 : S ≤ S * n ^ (q + 1) := le_mul_of_one_le_right
      ((abs_nonneg _).trans (hS 0 (Nat.zero_le _))) (one_le_pow₀ hn1)
    linarith [le_abs_self (f k), hS k le_rfl]
  rw [div_le_iff₀ h4] at h6
  refine h6.trans ?_
  have h7 : 0 ≤ (S + C * B) * (n : ℝ) ^ (q + 1) :=
    mul_nonneg (add_nonneg ((abs_nonneg _).trans (hS 0 (Nat.zero_le _))) hCB) (by positivity)
  calc _ ≤ (S + C * B) * (n : ℝ) ^ (q + 1) * n ^ k := mul_le_mul_of_nonneg_left h5 h7
    _ = _ := by ring

end TopComb
