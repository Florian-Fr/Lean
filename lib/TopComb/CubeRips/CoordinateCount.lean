module

public import TopComb.CubeRips.Bits
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Counting words with specified coordinates

The final subtraction in Theorem 1 of arXiv:2103.01040 removes the
words in which the higher of two specified one-bits is the leading bit.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset

variable {n : ℕ}

/-- Words agreeing with `y` on `s`. -/
def fixed (s : Finset (Fin n)) (y : Word n) : Finset (Word n) :=
  Fintype.piFinset (fun i => if i ∈ s then {y i} else univ)

theorem mem_fixed {x y : Word n} {s : Finset (Fin n)} :
    x ∈ fixed s y ↔ ∀ i ∈ s, x i = y i := by
  rw [fixed,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

theorem card_fixed (s : Finset (Fin n)) (y : Word n) :
    #(fixed s y) = 2^(n-#s) := by
  rw [fixed,Fintype.card_piFinset]
  have h (i : Fin n) : #(if i ∈ s then {y i} else (univ : Finset Bool)) =
      if i ∈ s then 1 else 2 := by
    split <;> simp
  have he : (univ.filter fun i => i ∉ s) = sᶜ := by ext; simp
  simp only [h]
  rw [prod_ite,he]
  simp [card_compl]

theorem mem_pos (x : Word n) (i : Fin n) : i.val+1 ∈ ones x ↔ x i = true := by
  rw [mem_ones_succ,Nat.testBit_ofBits_lt _ _ i.isLt]

private theorem marked_iff (x : Word n) (i j : Fin n) (h : j < i) :
    (i.val+1 ∈ ones x ∧ (∃ c ∈ ones x, i.val+1 < c) ∧ j.val+1 ∈ ones x) ↔
    x ∈ fixed {i,j} (fun _ => true) \
      fixed (insert j (Ici i)) (fun k => decide (k ≤ i)) := by
  simp only [mem_pos,mem_sdiff,mem_fixed,forall_mem_insert,mem_Ici,mem_singleton,forall_eq,
    decide_eq_true h.le]
  constructor
  · rintro ⟨hi,⟨c,hc,hc'⟩,hj⟩
    refine ⟨⟨hi,hj⟩,?_⟩
    obtain ⟨k,hk,rfl⟩ := (mem_ones _).mp hc
    have hik : i < k := Nat.succ_lt_succ_iff.mp hc'
    intro he
    have := he.2 k hik.le
    simp [hk,hik.not_ge] at this
  rintro ⟨⟨hi,hj⟩,he⟩
  refine ⟨hi,?_,hj⟩
  by_contra hh
  refine he ⟨hj,fun k hk => ?_⟩
  rcases hk.eq_or_lt with rfl|h'
  · simp [hi]
  rw [decide_eq_false h'.not_ge]
  exact Bool.eq_false_iff.mpr fun hk' =>
    hh ⟨_,(mem_pos x k).mpr hk',Nat.succ_lt_succ h'⟩

theorem card_marked (i j : Fin n) (h : j < i) :
    #{x : Word n | i.val+1 ∈ ones x ∧ (∃ c ∈ ones x, i.val+1 < c) ∧ j.val+1 ∈ ones x} =
      2^(n-2) - 2^(i.val-1) := by
  have hs : fixed (insert j (Ici i)) (fun k => decide (k ≤ i)) ⊆
      fixed {i,j} (fun _ => true) := by
    intro x hx
    simp only [mem_fixed,forall_mem_insert,mem_Ici,mem_singleton,forall_eq,
      decide_eq_true h.le] at hx ⊢
    exact ⟨by simpa using hx.2 i le_rfl,hx.1⟩
  have he : (univ.filter fun x : Word n => i.val+1 ∈ ones x ∧ (∃ c ∈ ones x, i.val+1 < c) ∧
      j.val+1 ∈ ones x) = fixed {i,j} (fun _ => true) \
      fixed (insert j (Ici i)) (fun k => decide (k ≤ i)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,marked_iff x i j h]
  have hj : j ∉ Ici i := by simp [h.not_ge]
  rw [he,card_sdiff_of_subset hs,card_fixed,card_fixed,card_insert_of_notMem hj,Fin.card_Ici]
  have hn : n - (n - i.val + 1) = i.val - 1 := by omega
  simp [hn,h.ne']

end TopComb.CubeRips
