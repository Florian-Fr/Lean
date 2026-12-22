module

public import NeuralCodes.Occurrence
public import NeuralCodes.ColumnTest
public import NeuralCodes.UniformWalk
public import NeuralCodes.SwitchMap
import Mathlib.Tactic.FinCases

/-!
# Identifying vertices of the fixed walks

The column in an excursion either comes from a pole or from the indicated
clause. A test of the signed literal decides which one to use.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT

variable {X : Type} {C : Ctx X} {i j : (x : X) → Pos (C.word x)}

private theorem digit_of (hi : At C i) : Digit C (fun x => (i x).val) :=
  Coord.digit ⟨i, hi, fun _ => rfl⟩

/-- Columns of the six vertices in a variable complex. -/
theorem At.seen_emb (hi : At C i) (r : Fin 6) :
    Seen C (fun x => column (emb ((C.word x).length + 1) (i x) r)) := by
  fin_cases r <;> simp [emb, column] <;>
    first | exact Seen.loc _ Digit.zero Digit.zero | exact Seen.loc _ (digit_of hi) Digit.zero

/-- Columns at the nine terminal steps of a gate walk. -/
theorem At.seen_end (hi : At C i) (g : Kind) (r : Fin 9) :
    Seen C (fun x => column (endVertex (gate g (i x)) r)) := by
  rcases g with ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;> fin_cases r <;>
    simp [endVertex, gate, column] <;>
    first | exact Seen.loc _ Digit.zero Digit.zero | exact Seen.loc _ (digit_of hi) Digit.zero

private theorem excursion (hi : At C i) (hj : At C j) (b : Bool) (k : Fin 3)
    (f p : Bool) :
    Seen C (fun x => column (if padFormula (C.word x) (j x) k = (i x, b)
      then Vertex.node (j x) f else Vertex.pole p)) := by
  refine (Seen.cond (hi.occurs hj b k)
    (Seen.loc (.node f) (digit_of hj) Digit.zero)
    (Seen.loc (.pole p) Digit.zero Digit.zero)).congr ?_
  intro x
  split <;> rfl

/-- Columns in the block for one variable or clause position. -/
theorem At.seen_block (hi : At C i) (hj : At C j) (g : Kind) (r : Fin 8) :
    Seen C (fun x => column (blockVertex (padFormula (C.word x)) (gate g (i x)) (j x) r)) := by
  cases g with
  | lit b =>
    fin_cases r <;> simp [gate, blockVertex, column] <;>
      first | exact Seen.loc _ Digit.zero Digit.zero | exact excursion hi hj b _ _ _
  | _ =>
    fin_cases r <;> simp [gate, blockVertex, column] <;>
      first | exact Seen.loc _ Digit.zero Digit.zero | exact Seen.loc _ (digit_of hj) Digit.zero

end NeuralCodes.Cook
