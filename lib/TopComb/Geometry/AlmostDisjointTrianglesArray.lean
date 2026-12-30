module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonals of an array of triangles

For the construction of I. Pak in Theorem 1.1 of Hexagon 2612.06757v2, index the chosen
diagonals by t from 0 to r − 1. Diagonal t has row minus column equal to t − ⌊r/2⌋.
-/

@[expose] public section

open Finset

namespace TopComb.AlmostDisjointTriangles

/-- A cell consists of a diagonal number and a position along the diagonal. -/
abbrev Cell := Σ _ : ℕ, ℕ

def row (r : ℕ) (i : Cell) : ℕ := i.2 + (i.1 - r / 2)
def col (r : ℕ) (i : Cell) : ℕ := i.2 + (r / 2 - i.1)

/-- The central r diagonals of the m by m array. -/
def cells (m r : ℕ) : Finset Cell :=
  (range r).sigma fun t => range (m - (t - r / 2 + (r / 2 - t)))

theorem cell_bounds {m r : ℕ} {i : Cell} (hi : i ∈ cells m r) :
    i.1 < r ∧ row r i < m ∧ col r i < m ∧ row r i + r / 2 = i.1 + col r i := by
  simp only [cells, mem_sigma, mem_range] at hi
  unfold row col
  omega

theorem cell_ext {r : ℕ} {i i' : Cell} (hj : row r i = row r i')
    (hk : col r i = col r i') : i = i' := by
  obtain ⟨t, s⟩ := i
  obtain ⟨t', s'⟩ := i'
  simp only [row, col] at hj hk
  have ht : t = t' := by omega
  have hs : s = s' := by omega
  rw [ht, hs]

private theorem twice_sum (n : ℕ) : (∑ i ∈ range n, i) * 2 + n = n ^ 2 := by
  rw [sum_range_id_mul_two]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one]; ring

private theorem offsets (r : ℕ) :
    (∑ t ∈ range r, (t - r / 2 + (r / 2 - t))) * 4 + r % 2 = r ^ 2 := by
  let o := r / 2
  let l := r - o
  have h : o + l = r := by unfold l o; omega
  have hs : (∑ t ∈ range r, (t - r / 2 + (r / 2 - t))) + (∑ i ∈ range o, i) =
      o * o + (∑ i ∈ range l, i) := by
    change (∑ t ∈ range r, (t - o + (o - t))) + _ = _
    nth_rw 1 [← h]
    rw [sum_range_add, add_right_comm, ← sum_add_distrib]
    congr 1
    · calc
        _ = ∑ _ ∈ range o, o := by
          apply sum_congr rfl
          intro i hi
          simp only [mem_range] at hi
          omega
        _ = _ := by simp
    · apply sum_congr rfl
      intro i _
      omega
  have ht : l = o ∧ r % 2 = 0 ∨ l = o + 1 ∧ r % 2 = 1 := by unfold l o; omega
  have he : l ^ 2 + o = o ^ 2 + l + 2 * o * (r % 2) := by
    rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> ring
  have hr : r ^ 2 = 4 * (o * o) + 4 * o * (r % 2) + r % 2 := by
    nth_rw 1 [← h]
    rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> ring
  have hmul : 4 * o * (r % 2) = 2 * (2 * o * (r % 2)) := by ring
  have ho := twice_sum o
  have hl := twice_sum l
  omega

/-- The number of triangles after the diagonal selection in Theorem 1.1 of
Hexagon 2612.06757v2. -/
theorem card_cells {m r : ℕ} (hm : m ≤ r + 1) (hr : r ≤ m + 1) :
    (cells m r).card = ((2 * m + r) ^ 2 + 3) / 12 := by
  have hs : (cells m r).card + (∑ t ∈ range r, (t - r / 2 + (r / 2 - t))) = r * m := by
    simp only [cells, card_sigma, card_range, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range r, m := by
        apply sum_congr rfl
        intro i hi
        simp only [mem_range] at hi
        omega
      _ = _ := by simp
  have hl : 12 * (r * m) ≤ (2 * m + r) ^ 2 + 3 * r ^ 2 := by
    rcases (show m = r ∨ m = r + 1 ∨ r = m + 1 by omega) with h|h|h
    · rw [h]; exact le_of_eq (by ring)
    · rw [h]; nlinarith
    · rw [h]; nlinarith
  have hu : (2 * m + r) ^ 2 + 3 * r ^ 2 ≤ 12 * (r * m) + 4 := by
    rcases (show m = r ∨ m = r + 1 ∨ r = m + 1 by omega) with h|h|h <;> rw [h] <;>
      nlinarith
  have := offsets r
  omega

end TopComb.AlmostDisjointTriangles
