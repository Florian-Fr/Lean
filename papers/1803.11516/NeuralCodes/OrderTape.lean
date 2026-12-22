module

public import NeuralCodes.Incidence

/-!
# Two-track certificates for collapsibility

A data row begins with `none`. A pair of faces begins with `some none`. Each subsequent bit
position carries the incidence bits of the two faces. In a data row they coincide.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

abbrev Letter := Option (Option (Bool × Bool))
abbrev Word := List Letter
abbrev ProofTape := List (Option (Bool × Bool))

def bits : Word → List (Bool × Bool)
  | some (some p) :: t => p :: bits t
  | _ => []

def track (i : Bool) (w : Word) : List Bool :=
  (bits w.tail).map (fun p => if i then p.2 else p.1)

def inputRow (w : Word) : Prop := w.head? = some none ∧ bits w.tail ≠ []

def pairRow (w : Word) : Prop := w.head? = some (some none)

def subBits : List Bool → List Bool → Prop
  | [], [] => True
  | a :: s, b :: t => (a = true → b = true) ∧ subBits s t
  | _, _ => False

def dataSymbol : Option Bool → Letter
  | none => none
  | some b => some (some (b, b))

def pack (w : Tape) (c : ProofTape) : Word :=
  none :: (w.map dataSymbol ++ some none :: c.map some)

end NeuralCodes.OrderCert
