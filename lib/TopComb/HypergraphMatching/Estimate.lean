module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A lower bound for the binomial difference in arXiv:1107.5544

Two applications of Pascal's identity bound the changes in the
binomial coefficients. This gives room for a degree sum in which
up to `t - 1` of the vertices count toward both terms.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

variable {n m k r : ℕ}

private theorem lower (m k : ℕ) {n : ℕ} (h : m ≤ n) :
    (n-m) * m.choose k ≤ n.choose (k+1) - m.choose (k+1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Nat.choose_succ_succ',Nat.succ_sub h,Nat.succ_mul]
    have := Nat.choose_le_choose k h
    have := Nat.choose_le_choose (k+1) h
    omega

private theorem upper (m k : ℕ) {n : ℕ} (h : m ≤ n) :
    n.choose (k+1) ≤ m.choose (k+1) + (n-m) * (n-1).choose k := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Nat.choose_succ_succ',Nat.succ_sub h,Nat.succ_mul,Nat.add_sub_cancel]
    have := Nat.mul_le_mul_left (n-m) (Nat.choose_le_choose k (Nat.sub_le n 1))
    omega

theorem fits (hk : 1 ≤ k) (hn : 3 * k^2 * r < n) : k * r < n := by
  have : k ≤ 3 * k^2 := by nlinarith
  exact (Nat.mul_le_mul_right r this).trans_lt hn

private theorem ratio (hk : 2 ≤ k) (hn : 3 * k^2 * (r+1) < n) :
    (3*k+1) * r * (n-2).choose (k-2) ≤ (n-1).choose (k-1) := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+2 := ⟨k-2,by omega⟩
  have hn' := fits (by omega) hn
  have hm : (3*(a+2)+1) * r * (a+1) ≤ n-1 := by
    have : (3*(a+2)+1) * r * (a+1) ≤ 3 * (a+2)^2 * (r+1) := by
      nlinarith [Nat.zero_le (a*r)]
    omega
  have hn2 : 2 ≤ n := by nlinarith
  obtain ⟨b,rfl⟩ : ∃ b, n = b+2 := ⟨n-2,by omega⟩
  simp only [Nat.add_sub_cancel,show b+2-1 = b+1 by omega,
    show a+2-1 = a+1 by omega] at hm ⊢
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
  rw [← Nat.add_one_mul_choose_eq b a]
  exact (mul_right_comm _ _ _).le.trans (Nat.mul_le_mul_right _ hm)

/-- Binomial estimate for the two degree bounds in the proof of Theorem 3.3.
Here `r` is the number of colors in a partial matching, equal to `t - 1`. -/
theorem degree_estimate (hk : 2 ≤ k) (hn : 3 * k^2 * (r+1) < n) :
    r * (k * r * (n-2).choose (k-2)) + r * k * (2 * r * (n-2).choose (k-2)) ≤
      n.choose k - (n-r).choose k := by
  by_cases hr : r = 0
  · simp [hr]
  have hrn : r < n :=
    (Nat.le_mul_of_pos_left r (by omega : 0 < k)).trans_lt
      ((Nat.mul_le_mul_left k (Nat.le_succ r)).trans_lt (fits (by omega) hn))
  have hu := upper (n-r) (k-2) (show n-r ≤ n-1 by omega)
  have hl := lower (n-r) (k-1) (show n-r ≤ n by omega)
  rw [show k-1+1 = k by omega,show n-(n-r) = r by omega] at hl
  rw [show k-2+1 = k-1 by omega,show n-1-1 = n-2 by omega] at hu
  have he := (ratio hk hn).trans (hu.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show n-1-(n-r) ≤ r by omega)) _))
  have h₁ : 3*k*r * (n-2).choose (k-2) ≤ (n-r).choose (k-1) := by
    nlinarith
  exact le_trans (by ring_nf; exact le_rfl) ((Nat.mul_le_mul_left r h₁).trans hl)

end TopComb.HypergraphMatching
