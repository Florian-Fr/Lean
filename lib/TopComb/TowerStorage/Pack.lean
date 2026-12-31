module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith

/-!
# Canonical addresses for unordered simplices

An insertion scan orders a list of vertex IDs. Packing then uses one
nonzero radix digit per ID. The zero word denotes the empty list. The
address bound is polynomial in the number of vertices for fixed dimension.
-/

@[expose] public section

universe u v w

namespace TopComb.TowerStorage

namespace Key

variable {m : ℕ}

/-- Insert an ID, counting comparisons and traversed list cells. -/
def put (a : Fin m) : List (Fin m) → List (Fin m) × ℕ
  | [] => ([a],1)
  | b :: L => if a ≤ b then (a :: b :: L,2) else
      let t := put a L
      (b :: t.1,t.2 + 2)

theorem put_spec (a : Fin m) (L : List (Fin m)) :
    (put a L).1 = List.orderedInsert (· ≤ ·) a L ∧ (put a L).2 ≤ 2*L.length + 1 := by
  induction L with
  | nil => simp [put]
  | cons b L ih =>
    rw [put,List.orderedInsert_cons,List.length_cons]
    split <;> simp only [ih.1,true_and] <;> omega

/-- Sorting a record by vertex IDs, with the total number of charged steps. -/
def order : List (Fin m) → List (Fin m) × ℕ
  | [] => ([],0)
  | a :: L =>
      let t := order L
      let r := put a t.1
      (r.1,r.2 + t.2)

theorem order_spec (L : List (Fin m)) :
    (order L).1 = List.insertionSort (· ≤ ·) L ∧ (order L).2 ≤ L.length^2 := by
  induction L with
  | nil => simp [order]
  | cons a L ih =>
    have hi := put_spec a (order L).1
    rw [ih.1,(List.perm_insertionSort (· ≤ ·) L).length_eq] at hi
    simp only [order,ih.1,hi.1,List.insertionSort_cons,List.length_cons,true_and]
    nlinarith only [hi.2,ih.2]

theorem order_eq (L : List (Fin m)) (h : L.Nodup) :
    (order L).1 = L.toFinset.sort (· ≤ ·) := by
  rw [(order_spec L).1]
  have e := List.perm_insertionSort (· ≤ ·) L
  have he := (List.toFinset_sort (· ≤ ·) (e.nodup_iff.mpr h)).mpr
    (List.pairwise_insertionSort _ _)
  rw [List.toFinset_eq_of_perm _ _ e] at he
  exact he.symm

/-- Least significant digit first, numbered from one. -/
def pack : List (Fin m) → ℕ
  | [] => 0
  | a :: L => a.val+1 + (m+1) * pack L

theorem pack_inj : Function.Injective (@pack m) := by
  intro L K h
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons => rw [pack,pack] at h; omega
  | cons a L ih =>
    cases K with
    | nil => simp [pack] at h
    | cons b K =>
      rw [pack,pack] at h
      have he := congrArg (· % (m+1)) h
      simp only [Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.succ_lt_succ a.isLt),
        Nat.mod_eq_of_lt (Nat.succ_lt_succ b.isLt)] at he
      obtain rfl : a = b := Fin.ext (Nat.succ.inj he)
      exact congrArg (List.cons _) (ih (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _)
        (Nat.add_left_cancel h)))

theorem pack_bound (L : List (Fin m)) : pack L < (m+1)^L.length := by
  induction L with
  | nil => simp [pack]
  | cons a L ih =>
    rw [pack,List.length_cons,pow_succ]
    nlinarith only [Nat.mul_le_mul_left (m+1) ih,a.isLt]

end Key

end TopComb.TowerStorage
