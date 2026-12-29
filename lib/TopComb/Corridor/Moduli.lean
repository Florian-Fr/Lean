module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A choice of periods for long corridors -/

@[expose] public section
namespace TopComb.Corridor
open Finset

variable {c : ℕ}

private theorem prod_coprime {a : ℕ} {s : Finset ℕ} {p : ℕ → ℕ}
    (h : ∀ i ∈ s, a.Coprime (p i)) : a.Coprime (∏ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul_right (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The product of all the observed periods divides a common displacement. -/
theorem periods_dvd {p : ℕ → ℕ} {N : ℕ} (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (p i).Coprime (p j))
    (hc : ∀ i ∈ s, c.Coprime (p i)) (hn : c ∣ N) (hd : ∀ i ∈ s, p i ∣ N) :
    c * (∏ i ∈ s, p i) ∣ N := by
  apply (prod_coprime hc).mul_dvd_of_dvd_of_dvd hn
  clear hc
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have he := prod_coprime (s := s) (p := p) fun j hj =>
      h i (mem_insert_self ..) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    exact he.mul_dvd_of_dvd_of_dvd (hd i (mem_insert_self ..))
      (ih (fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
        (fun x hx => hd x (mem_insert_of_mem hx)))

private theorem close_powers {k l : ℕ} (hl : 2*l ≤ k) (hk : 0 < k) :
    (k+1)^l ≤ 2*k^l := by
  have aux (i : ℕ) (hi : i ≤ k) : (k-i)*(k+1)^i ≤ k*k^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, ← mul_assoc k, ← mul_assoc, mul_right_comm]
      apply le_trans _ (Nat.mul_le_mul_right k (ih (by omega)))
      rw [mul_right_comm (k-i)]
      apply Nat.mul_le_mul_right
      have ht : k-i = k-(i+1)+1 := by omega
      rw [ht]
      nlinarith [Nat.sub_le k (i+1)]
  apply Nat.le_of_mul_le_mul_left _ hk
  have ht := Nat.mul_le_mul_right ((k+1)^l) (show k ≤ 2*(k-l) by omega)
  nlinarith [aux l (by omega)]

/-- For arbitrarily large `m`, there are `c` pairwise coprime periods
coprime to `c`, all between `q` and `m`, with `m^l ≤ 2 q^l`. -/
theorem periods (hc : 0 < c) (l n : ℕ) :
    ∃ (m q : ℕ) (p : ℕ → ℕ), n < m ∧ m = (n+2*l+2) * (c*c.factorial) ∧
      0 < q ∧ m^l ≤ 2*q^l ∧
      (∀ i < c, q ≤ p i ∧ p i ≤ m ∧ c.Coprime (p i)) ∧
      ∀ i < c, ∀ j < c, i ≠ j → (p i).Coprime (p j) := by
  let k := n + 2*l + 1
  let H := c * c.factorial
  let p (i) := 1 + (k*c+i)*c.factorial
  have hf := Nat.factorial_pos c
  have hH : 0 < H := Nat.mul_pos hc hf
  have hco (i) : (p i).Coprime c.factorial :=
    (Nat.coprime_add_mul_right_left ..).mpr (Nat.coprime_one_left _)
  have hle (i j) (hij : i < j) (hj : j < c) : (p i).Coprime (p j) := by
    have h : (p i).Coprime (j-i) :=
      (hco i).of_dvd_right (Nat.dvd_factorial (by omega) (by omega))
    rw [show p j = p i + (j-i)*c.factorial by
      unfold p
      rw [add_assoc, ← add_mul, add_assoc, Nat.add_sub_cancel' hij.le]]
    exact (Nat.coprime_self_add_right ..).mpr (h.mul_right (hco i))
  have hk : 0 < k := by unfold k; omega
  refine ⟨(k+1)*H,k*H,p,?_,rfl,Nat.mul_pos hk hH,?_,?_,?_⟩
  · exact lt_of_lt_of_le (show n < k+1 by unfold k; omega) (Nat.le_mul_of_pos_right _ hH)
  · rw [mul_pow (k+1) H,mul_pow k H,← mul_assoc]
    exact Nat.mul_le_mul_right _ (close_powers (l := l) (by unfold k; omega) hk)
  · intro i hi
    refine ⟨?_,?_,((hco i).of_dvd_right (Nat.dvd_factorial hc le_rfl)).symm⟩
    · unfold p H
      rw [← mul_assoc]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ i)) (by omega)
    · unfold p H
      rw [← mul_assoc,add_mul k 1,one_mul]
      nlinarith [Nat.mul_le_mul_right c.factorial (show k*c+i+1 ≤ k*c+c by omega)]
  · intro i hi j hj hn
    rcases lt_or_gt_of_ne hn with ht|ht
    · exact hle i j ht hj
    · exact (hle j i ht hi).symm

end TopComb.Corridor
