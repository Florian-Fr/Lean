module

public import NeuralCodes.Network
public import NeuralCodes.Digits
public import Mathlib.Data.Fintype.EquivFin

/-!
# Columns for variables and gates

Two position indices and one finite label suffice to name a vertex. One position
selects the variable or clause of a gate. The other selects a block of its boundary.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT SAT.Vertex

/-- Kind of a gate, omitting its index. -/
inductive Kind
  | lit (b : Bool)
  | disj (f : Bool)
  | stop
  deriving Fintype, DecidableEq

/-- The first digit of a column. -/
inductive Ink
  | pole (b : Bool)
  | foot (b : Bool)
  | tip (b : Bool)
  | aux (b : Bool)
  | node (b : Bool)
  | last
  | center (g : Kind)
  | body (g : Kind) (r : Fin 8)
  | tail (g : Kind) (r : Fin 9)
  deriving Fintype, DecidableEq

abbrev width := Fintype.card Ink

variable {s : ℕ}

def gate (g : Kind) (i : Fin s) : Gate s s :=
  match g with
  | .lit b => .lit i b
  | .disj f => .orGate i f
  | .stop => .finish

def kind : Gate s s → Kind
  | .lit _ b => .lit b
  | .orGate _ f => .disj f
  | .finish => .stop

def number : Gate s s → ℕ
  | .lit i _ | .orGate i _ => i.val
  | .finish => 0

/-- A mixed radix numeral with two digits in base `s`. -/
noncomputable def loc (s : ℕ) (a : Ink) (i j : ℕ) : ℕ :=
  ((Fintype.equivFin Ink a).val * s + i) * s + j

/-- The center is followed by the eight-step blocks and the final nine steps. -/
noncomputable def column : Vertex s s → ℕ
  | .pole b => loc s (.pole b) 0 0
  | .foot i b => loc s (.foot b) i.val 0
  | .tip i b => loc s (.tip b) i.val 0
  | .aux i b => loc s (.aux b) i.val 0
  | .node j b => loc s (.node b) j.val 0
  | .last => loc s .last 0 0
  | .inside g 0 => loc s (.center (kind g)) (number g) 0
  | .inside g (k + 1) =>
    if k < 8 * s then
      loc s (.body (kind g) ⟨k % 8, by omega⟩) (number g) (k / 8)
    else
      loc s (.tail (kind g) ⟨(k - 8 * s) % 9, by omega⟩) (number g) 0

end NeuralCodes.Cook
