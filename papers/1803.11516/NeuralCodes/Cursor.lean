module

public import NeuralCodes.WriterLogic
public import NeuralCodes.StackLogic
public import NeuralCodes.Incidence

/-!
# Cursors for nested enumeration

A context records the word and the suffixes already chosen by surrounding loops.
A test or output program may use extra copies of the word as fresh cursors.
-/

@[expose] public section

namespace NeuralCodes.Cook

open NeuralCodes.Stack

/-- A family of inputs with a fixed number of cursors in use. -/
structure Ctx (X : Type) where
  word : X → List Bool
  used : ℕ
  track : ℕ → X → Tape
  fresh : ∀ i, used ≤ i → ∀ x, track i x = (word x).map some

variable {X : Type} (C : Ctx X)

/-- First-order conditions checked by polynomial time stack programs. -/
def Test (P : X → Prop) : Prop :=
  ∃ k : ℕ, ∀ n ≥ k, ∃ Q : (Fin n → Tape) → Prop,
    Tests (fun i => C.used ≤ i.val) Q ∧ ∀ x, Q (fun i => C.track i.val x) ↔ P x

/-- Lists of output symbols produced by polynomial time stack programs. -/
def Write (f : X → Tape) : Prop :=
  ∃ k : ℕ, ∀ n ≥ k, ∃ g : (Fin n → Tape) → Tape,
    Prints (fun i => C.used ≤ i.val) g ∧ ∀ x, g (fun i => C.track i.val x) = f x

abbrev Pos (w : List Bool) := Fin (w.length + 1)

/-- A position is accessible when the suffix there is in one of the cursors. -/
def At (i : (x : X) → Pos (C.word x)) : Prop :=
  ∃ a : ℕ, a < C.used ∧ ∀ x, C.track a x = ((C.word x).drop (i x).val).map some

abbrev More := Σ x, Pos (C.word x)

/-- Extend a context by one suffix. -/
def push : Ctx (More C) where
  word x := C.word x.1
  used := C.used + 1
  track i x := if i = C.used then ((C.word x.1).drop x.2.val).map some else C.track i x.1
  fresh i h x := by
    simp only [ite_eq_right (show i ≠ C.used by omega)]
    exact C.fresh _ (by omega) _

end NeuralCodes.Cook
