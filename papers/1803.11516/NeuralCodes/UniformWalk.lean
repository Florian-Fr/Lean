module

public import NeuralCodes.GateWalk

/-!
# Fixed blocks for boundary walks

For one clause position per variable, a gate walk has eight steps per position and
nine terminal steps. Every block starts at the same pole. An excursion from a pole
along the axis and back replaces each unused literal occurrence.
-/

@[expose] public section

namespace NeuralCodes.SAT

open Vertex

variable {s : ℕ}

/-- The block indexed by one position of a formula. -/
def blockVertex (φ : Formula s s) (g : Gate s s) (j : Fin s) : Fin 8 → Vertex s s :=
  match g with
  | .lit i b =>
    ![pole true, if φ j 0 = (i, b) then node j true else pole false,
      pole true, pole false, if φ j 1 = (i, b) then node j true else pole true,
      pole false, if φ j 2 = (i, b) then node j false else pole true, pole false]
  | .orGate _ _ =>
    ![pole true, pole false, pole true, pole false, pole true, pole false, pole true, pole false]
  | .finish =>
    ![pole true, foot j true, foot j false, foot j true, pole true, pole false, foot j false,
      pole false]

/-- A terminal block that traverses the port edges exactly once. -/
def endVertex (g : Gate s s) : Fin 9 → Vertex s s :=
  match g with
  | .lit i true =>
    ![pole true, pole false, pole true, aux i true, tip i true, aux i true, pole true,
      aux i true, tip i true]
  | .lit i false =>
    ![pole true, pole false, aux i false, tip i false, aux i false, pole false, aux i false,
      tip i false, pole false]
  | .orGate j f =>
    ![pole true, pole false, pole true, if f then node j false else last,
      pole true, pole false, pole true, pole false, node j f]
  | .finish =>
    ![pole true, pole false, pole true, pole false, last, pole false, pole true, pole false, last]

/-- Positions in the eight-step blocks and the terminal block. -/
abbrev Slot (s : ℕ) := (Fin s × Fin 8) ⊕ Fin 9

/-- The unordered edge traversed at a position, following each block cyclically. -/
def slotEdge (φ : Formula s s) (g : Gate s s) : Slot s → Finset (Vertex s s)
  | .inl (j, r) => {blockVertex φ g j r, blockVertex φ g j (r + 1)}
  | .inr r => {endVertex g r, endVertex g (r + 1)}

/-- Write positions in the order of the blocks, with the terminal block last. -/
def slotIndex : Slot s ≃ Fin (8 * s + 9) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm s 8)))
    (Equiv.refl (Fin 9))).trans finSumFinEquiv

@[simp]
theorem slotIndex_block (j : Fin s) (r : Fin 8) :
    (slotIndex (.inl (j, r))).val = 8 * j.val + r.val := by
  simp [slotIndex, finProdFinEquiv, Nat.add_comm]

@[simp]
theorem slotIndex_end (r : Fin 9) :
    (slotIndex (s := s) (.inr r)).val = 8 * s + r.val := by
  simp [slotIndex]

/-- Traverse the blocks in order and return from the terminal block to the first one. -/
def after [NeZero s] : Slot s → Slot s
  | .inl (j, r) =>
    if r.val + 1 < 8 then .inl (j, r + 1)
    else if hj : j.val + 1 < s then .inl (⟨j.val + 1, hj⟩, 0) else .inr 0
  | .inr r => if r.val + 1 < 9 then .inr (r + 1) else .inl (0, 0)

theorem slotIndex_after [NeZero s] (t : Slot s) :
    slotIndex (after t) = slotIndex t + 1 := by
  apply Fin.ext
  rw [Fin.val_add_one]
  rcases t with ⟨j, r⟩ | r
  · have hn : slotIndex (.inl (j, r)) ≠ Fin.last (8 * s + 8) := by
      intro h
      have hh := congrArg Fin.val h
      rw [slotIndex_block, Fin.val_last] at hh
      omega
    rw [ite_eq_right hn, slotIndex_block, after]
    split
    · rw [slotIndex_block, Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]
      omega
    split
    · rw [slotIndex_block, Fin.val_zero]
      dsimp only
      omega
    · rw [slotIndex_end, Fin.val_zero]
      omega
  · have he : slotIndex (s := s) (.inr r) = Fin.last (8 * s + 8) ↔ r.val = 8 := by
      rw [Fin.ext_iff, slotIndex_end, Fin.val_last, Nat.add_right_inj]
    simp only [after, he, slotIndex_end]
    split
    · rw [slotIndex_end, Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]
      split <;> omega
    · rw [slotIndex_block, Fin.val_zero, Fin.val_zero]
      split <;> omega

/-- The boundary vertex at a position. -/
def slotVertex (φ : Formula s s) (g : Gate s s) : Slot s → Vertex s s
  | .inl (j, r) => blockVertex φ g j r
  | .inr r => endVertex g r

/-- The walk obtained by concatenating the blocks in order. -/
def uniformWalk (φ : Formula s s) (g : Gate s s) : Fin (8 * s + 9) → Vertex s s :=
  slotVertex φ g ∘ slotIndex.symm

@[simp]
theorem uniformWalk_slot (φ : Formula s s) (g : Gate s s) (t : Slot s) :
    uniformWalk φ g (slotIndex t) = slotVertex φ g t :=
  congrArg (slotVertex φ g) (slotIndex.symm_apply_apply t)

@[simp]
theorem blockVertex_zero (φ : Formula s s) (g : Gate s s) (j : Fin s) :
    blockVertex φ g j 0 = pole true := by
  cases g <;> rfl

@[simp]
theorem endVertex_zero (g : Gate s s) : endVertex g 0 = pole true := by
  rcases g with ⟨i, _ | _⟩ | _ | _ <;> rfl

/-- Joining at the common pole preserves the edges of each cyclic block. -/
theorem uniformWalk_edge [NeZero s] (φ : Formula s s) (g : Gate s s) (t : Slot s) :
    ({uniformWalk φ g (slotIndex t), uniformWalk φ g (slotIndex t + 1)} : Finset _) =
      slotEdge φ g t := by
  rw [← slotIndex_after, uniformWalk_slot, uniformWalk_slot]
  rcases t with ⟨j, r⟩ | r
  · rw [after]
    split
    · rfl
    have hr : r = Fin.last 7 := by rw [Fin.ext_iff, Fin.val_last]; omega
    subst r
    split <;>
      simp only [slotEdge, slotVertex, Fin.last_add_one, blockVertex_zero, endVertex_zero]
  · rw [after]
    split
    · rfl
    have hr : r = Fin.last 8 := by rw [Fin.ext_iff, Fin.val_last]; omega
    subst r
    simp only [slotEdge, slotVertex, Fin.last_add_one, blockVertex_zero, endVertex_zero]

end NeuralCodes.SAT
