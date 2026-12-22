module

public import NeuralCodes.CursorAtoms
public import NeuralCodes.CursorLogic
public import NeuralCodes.CursorLoop

/-!
# Polynomial ranges represented by cursors

The first digit has a fixed finite range. Every subsequent digit is a cursor into
the word, with the empty suffix included. This gives a polynomial number of indices.
-/

@[expose] public section

namespace NeuralCodes.Cook

variable {X Y Z : Type}

/-- The number of indices with `d` cursor digits and `c` possible leading digits. -/
def span (c d : ℕ) (w : List Bool) : ℕ := c * (w.length + 1) ^ d

/-- An index expressed by a leading constant followed by cursor positions. -/
def Index (C : Ctx X) (c : ℕ) : ℕ → (X → ℕ) → Prop
  | 0, i => ∃ a : ℕ, a < c ∧ ∀ x, i x = a
  | d + 1, i => ∃ (u : X → ℕ) (v : (x : X) → Pos (C.word x)),
    Index C c d u ∧ At C v ∧ ∀ x, i x = u x * ((C.word x).length + 1) + (v x).val

/-- A projection to an enclosing context with all its cursors preserved. -/
structure Ext (C : Ctx X) (D : Ctx Y) (ρ : Y → X) : Prop where
  word : ∀ y, D.word y = C.word (ρ y)
  le : C.used ≤ D.used
  track : ∀ i, i < C.used → ∀ y, D.track i y = C.track i (ρ y)

end NeuralCodes.Cook
