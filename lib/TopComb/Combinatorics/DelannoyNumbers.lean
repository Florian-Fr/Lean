module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delannoy numbers

The Delannoy number `D(p, q)` is the number of lattice paths from `(0, 0)` to `(p, q)` with the
steps `(1, 0)`, `(0, 1)` and `(1, 1)`. The paths are given here by their words. The inequality
`(p + 1) D(p + 1, q) ≤ (p + 1 + 2 q) D(p, q)` leads to a bound for the product of the numbers on an
antidiagonal.

## Main definitions

* `TopComb.LatticeStep`, `TopComb.delannoyWords p q`: the steps and the words of the paths from
  `(0, 0)` to `(p, q)`.
* `TopComb.delannoyNumber p q`: the Delannoy number.

## Main results

* `TopComb.card_delannoyWords_le`: there are at most `D(p, q)` words.
* `TopComb.succ_mul_delannoyNumber_le`: the inequality for neighbouring numbers.
* `TopComb.prod_delannoyNumber_le`: `∏_{p ≤ m} D(p, m - p) ≤ ∏_{j < m} C(2 j + 1, j) ≤ 2 ^ (m ^ 2)`.
-/

@[expose] public section

open Finset

namespace TopComb

/-- The steps `(1, 0)`, `(0, 1)` and `(1, 1)` of a lattice path. -/
inductive LatticeStep
  /-- The step `(1, 0)`. -/
  | right
  /-- The step `(0, 1)`. -/
  | up
  /-- The step `(1, 1)`. -/
  | diagonal
  deriving DecidableEq

/-- The words of the lattice paths from `(0, 0)` to `(p, q)`. -/
def delannoyWords : ℕ → ℕ → Finset (List LatticeStep)
  | 0, 0 => {[]}
  | p + 1, 0 => (delannoyWords p 0).image (.right :: ·)
  | 0, q + 1 => (delannoyWords 0 q).image (.up :: ·)
  | p + 1, q + 1 => (delannoyWords p (q + 1)).image (.right :: ·) ∪
      ((delannoyWords (p + 1) q).image (.up :: ·) ∪ (delannoyWords p q).image (.diagonal :: ·))

/-- **The Delannoy numbers**, given by their recurrence. -/
def delannoyNumber : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | p + 1, q + 1 => delannoyNumber p (q + 1) + delannoyNumber (p + 1) q + delannoyNumber p q

theorem right_cons_mem_delannoyWords {p q : ℕ} {w : List LatticeStep}
    (h : w ∈ delannoyWords p q) : .right :: w ∈ delannoyWords (p + 1) q := by
  cases q <;> rw [delannoyWords]
  · exact mem_image_of_mem _ h
  · exact mem_union_left _ (mem_image_of_mem _ h)

theorem up_cons_mem_delannoyWords {p q : ℕ} {w : List LatticeStep}
    (h : w ∈ delannoyWords p q) : .up :: w ∈ delannoyWords p (q + 1) := by
  cases p <;> rw [delannoyWords]
  · exact mem_image_of_mem _ h
  · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h))

theorem diagonal_cons_mem_delannoyWords {p q : ℕ} {w : List LatticeStep}
    (h : w ∈ delannoyWords p q) : .diagonal :: w ∈ delannoyWords (p + 1) (q + 1) := by
  rw [delannoyWords]
  exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))

theorem card_delannoyWords_le (p q : ℕ) : #(delannoyWords p q) ≤ delannoyNumber p q := by
  induction p, q using delannoyWords.induct with
  | case1 => simp [delannoyWords, delannoyNumber]
  | case2 p ih =>
    rw [delannoyWords, delannoyNumber]
    refine card_image_le.trans (ih.trans ?_)
    cases p <;> simp [delannoyNumber]
  | case3 q ih =>
    rw [delannoyWords, delannoyNumber]
    refine card_image_le.trans (ih.trans ?_)
    simp [delannoyNumber]
  | case4 p q ih1 ih2 ih3 =>
    rw [delannoyWords, delannoyNumber, add_assoc]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ih1)
      ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ih2)
        (card_image_le.trans ih3))))

theorem delannoyNumber_zero_left (q : ℕ) : delannoyNumber 0 q = 1 := by
  rw [delannoyNumber]

theorem delannoyNumber_zero_right (p : ℕ) : delannoyNumber p 0 = 1 := by
  cases p <;> rw [delannoyNumber]

theorem delannoyNumber_succ_succ (p q : ℕ) : delannoyNumber (p + 1) (q + 1) =
    delannoyNumber p (q + 1) + delannoyNumber (p + 1) q + delannoyNumber p q := by
  rw [delannoyNumber]

private theorem delannoyNumber_step (q : ℕ) : ∀ p,
    (p + 1) * delannoyNumber (p + 1) q ≤ (p + 1 + 2 * q) * delannoyNumber p q ∧
      (p + q + 1) * delannoyNumber p q ≤ (q + 1) * delannoyNumber p (q + 1) := by
  -- the second inequality for `p + 1` follows from both for `p`
  have key : ∀ q, (∀ p, (p + 1) * delannoyNumber (p + 1) q ≤
      (p + 1 + 2 * q) * delannoyNumber p q) → ∀ p,
        (p + q + 1) * delannoyNumber p q ≤ (q + 1) * delannoyNumber p (q + 1) := by
    intro q h p
    induction p with
    | zero => simp [delannoyNumber]
    | succ p ih =>
      have h1 := h p
      rw [delannoyNumber_succ_succ]
      nlinarith
  induction q with
  | zero =>
    have h : ∀ p, (p + 1) * delannoyNumber (p + 1) 0 ≤ (p + 1 + 2 * 0) * delannoyNumber p 0 :=
      fun p => by simp [delannoyNumber_zero_right]
    exact fun p => ⟨h p, key 0 h p⟩
  | succ q ih =>
    have h : ∀ p, (p + 1) * delannoyNumber (p + 1) (q + 1) ≤
        (p + 1 + 2 * (q + 1)) * delannoyNumber p (q + 1) := by
      intro p
      obtain ⟨h1, h2⟩ := ih p
      rw [delannoyNumber_succ_succ]
      nlinarith
    exact fun p => ⟨h p, key (q + 1) h p⟩

/-- Neighbouring Delannoy numbers: `(p + 1) D(p + 1, q) ≤ (p + 1 + 2 q) D(p, q)`. -/
theorem succ_mul_delannoyNumber_le (p q : ℕ) :
    (p + 1) * delannoyNumber (p + 1) q ≤ (p + 1 + 2 * q) * delannoyNumber p q :=
  (delannoyNumber_step q p).1

/-- **The product of the Delannoy numbers on an antidiagonal** is at most a product of binomial
coefficients. -/
theorem prod_delannoyNumber_le_prod_choose (m : ℕ) :
    ∏ p ∈ range (m + 1), delannoyNumber p (m - p) ≤ ∏ j ∈ range m, (2 * j + 1).choose j := by
  induction m with
  | zero => simp [delannoyNumber]
  | succ m ih =>
    rw [prod_range_succ', prod_range_succ (fun j => (2 * j + 1).choose j)]
    rw [delannoyNumber_zero_left, mul_one]
    have h1 : (∏ p ∈ range (m + 1), (p + 1)) * ∏ p ∈ range (m + 1), delannoyNumber (p + 1) (m - p) ≤
        (∏ p ∈ range (m + 1), (2 * m + 1 - p)) *
          ∏ p ∈ range (m + 1), delannoyNumber p (m - p) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_le_prod fun p hp => (succ_mul_delannoyNumber_le p (m - p)).trans_eq ?_
      have := mem_range.1 hp
      congr 1
      omega
    rw [prod_range_add_one_eq_factorial, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_half, mul_assoc] at h1
    have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos _)
    simp only [Nat.add_sub_add_right]
    refine h2.trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ ih

/-- The product of the binomial coefficients `C(2 j + 1, j)`, `j < m`, is at most `2 ^ (m ^ 2)`. -/
theorem prod_choose_two_mul_add_one_le (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 1).choose j ≤ 2 ^ m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    refine (Nat.mul_le_mul ih (Nat.choose_middle_le_pow m)).trans ?_
    rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem prod_delannoyNumber_le (m : ℕ) :
    ∏ p ∈ range (m + 1), delannoyNumber p (m - p) ≤ 2 ^ m ^ 2 :=
  (prod_delannoyNumber_le_prod_choose m).trans (prod_choose_two_mul_add_one_le m)

end TopComb
