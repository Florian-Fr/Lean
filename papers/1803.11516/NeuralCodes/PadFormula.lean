module

public import NeuralCodes.SatTest
public import NeuralCodes.Cursor

/-!
# Padding a formula by positions of its encoding

The zeros just before the clauses identify their positions. Every other position
carries a tautology. Variables are indexed by suffix length.
-/

@[expose] public section

namespace NeuralCodes.Cook

/-- A suffix starts with the zero that precedes a clause. -/
def live (t : Tape) : Prop :=
  t.head? = some (some false) ∧ 0 < Cert.zeros t.tail ∧ Cert.zeros t.tail % 3 = 0

instance (t : Tape) : Decidable (live t) := by unfold live; infer_instance

/-- One clause per position, including the end of the word. -/
def padFormula (w : List Bool) : SAT.Formula (w.length + 1) (w.length + 1) :=
  fun j k =>
    let t := (w.drop j.val).map some
    if live t then
      (⟨w.length - Cert.entry t k / 2, by omega⟩, decide (Cert.entry t k % 2 = 1))
    else (⟨w.length, by omega⟩, decide (k = 0))

end NeuralCodes.Cook
