module

public import NeuralCodes.UniformWalk
public import NeuralCodes.Gates
public import NeuralCodes.ColumnTest

/-!
# Column tests for the private vertices of a gate disk

Each ring position uses either a block index and a step within the block or a
step in the terminal block. Passing the last step of a block can advance the
block index, enter the terminal block or return to the initial position.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT

variable {s : ℕ}

/-- The private vertex of the ring at a given position of the walk. -/
def rim (g : Gate s s) (t : Slot s) := ring g (slotIndex t)

private theorem kind_gate (g : Kind) (i : Fin s) : kind (gate g i) = g := by
  cases g <;> rfl

private theorem column_block (g : Kind) (i j : Fin s) (r : Fin 8) :
    column (rim (gate g i) (.inl (j, r))) =
      loc s (.body g r) (number (gate g i)) j.val := by
  have hlt : 8 * j.val + r.val < 8 * s := by omega
  simp only [rim, ring, column, slotIndex_block, ite_eq_left hlt, kind_gate]
  have hmod : (8 * j.val + r.val) % 8 = r.val := by omega
  have hdiv : (8 * j.val + r.val) / 8 = j.val := by omega
  simp only [hmod, hdiv]

private theorem column_end (g : Kind) (i : Fin s) (r : Fin 9) :
    column (rim (gate g i) (.inr r)) =
      loc s (.tail g r) (number (gate g i)) 0 := by
  simp only [rim, ring, column, slotIndex_end, ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
    kind_gate, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt r.isLt]

variable {X : Type} {C : Ctx X} {i j : (x : X) → Pos (C.word x)}

private theorem number_digit (hi : At C i) (g : Kind) :
    Digit C (fun x => number (gate g (i x))) := by
  have hd : Coord C (fun x => (i x).val) := ⟨i, hi, fun _ => rfl⟩
  cases g with
  | lit | disj => exact hd.digit
  | stop => exact Digit.zero

/-- Column test for the center of the disk. -/
theorem At.seen_center (hi : At C i) (g : Kind) :
    Seen C (fun x => column (Vertex.inside (gate g (i x)) 0)) := by
  exact (Seen.loc (.center g) (number_digit hi g) Digit.zero).congr
    (fun x => by simp only [column, kind_gate])

/-- Column test for a ring vertex in an indexed block. -/
theorem At.seen_rim_block (hi : At C i) (hj : At C j) (g : Kind) (r : Fin 8) :
    Seen C (fun x => column (rim (gate g (i x)) (.inl (j x, r)))) := by
  have hd : Coord C (fun x => (j x).val) := ⟨j, hj, fun _ => rfl⟩
  exact (Seen.loc (.body g r) (number_digit hi g) hd.digit).congr
    (fun x => (column_block g (i x) (j x) r).symm)

/-- Column test for a ring vertex in the terminal block. -/
theorem At.seen_rim_end (hi : At C i) (g : Kind) (r : Fin 9) :
    Seen C (fun x => column (rim (gate g (i x)) (.inr r))) := by
  exact (Seen.loc (.tail g r) (number_digit hi g) Digit.zero).congr
    (fun x => (column_end g (i x) r).symm)

private theorem next_digit (hj : At C j) :
    Digit C (fun x => if (j x).val = (C.word x).length then 0 else (j x).val + 1) := by
  have hd : Coord C (fun x => (j x).val) := ⟨j, hj, fun _ => rfl⟩
  constructor
  · intro x
    have := (j x).isLt
    dsimp only
    split <;> omega
  intro k hk
  apply ((hj.last.conj hk.first).disj (hj.last.neg.conj (hd.next hk))).congr
  intro x
  dsimp only
  split <;> omega

/-- Test the successor of an indexed position, including entry into the terminal block. -/
theorem At.seen_after_block (hi : At C i) (hj : At C j) (g : Kind) (r : Fin 8) :
    Seen C (fun x => column (rim (gate g (i x)) (after (.inl (j x, r))))) := by
  by_cases hr : r.val + 1 < 8
  · simpa only [after, ite_eq_left hr] using hi.seen_rim_block hj g (r + 1)
  apply (Seen.cond hj.last (hi.seen_rim_end g 0)
    (Seen.loc (.body g 0) (number_digit hi g) (next_digit hj))).congr
  intro x
  rw [after, ite_eq_right hr]
  have := (j x).isLt
  by_cases hlast : (j x).val = (C.word x).length
  · rw [ite_eq_left hlast, dite_eq_right (by omega)]
  · rw [ite_eq_right hlast, ite_eq_right hlast, dite_eq_left (by omega), column_block]

/-- The successor of the last terminal step is the first ring vertex of block zero. -/
theorem At.seen_after_end (hi : At C i) (g : Kind) (r : Fin 9) :
    Seen C (fun x => column (rim (gate g (i x)) (after (.inr r)))) := by
  by_cases hr : r.val + 1 < 9
  · simpa only [after, ite_eq_left hr] using hi.seen_rim_end g (r + 1)
  exact (Seen.loc (.body g 0) (number_digit hi g) Digit.zero).congr
    (fun x => by rw [after, ite_eq_right hr, column_block]; rfl)

end NeuralCodes.Cook
