module

public import NeuralCodes.Checker
public import NeuralCodes.BinaryReduction

/-!
# Reading certificates of satisfiability

The certificate has one bit per variable. In a literal block every second one advances
the assignment cursor. The final parity gives the sign. A clause begins after a zero
when a positive multiple of three blocks remains before the delimiter.
-/

@[expose] public section

namespace NeuralCodes.Cook.Cert

def data (s : Tape) : Tape := s.takeWhile Option.isSome

def zeros (s : Tape) := (data s).count (some false)

def Shape (s : Tape) : Prop :=
  (data s).getLast? = some (some false) ∧ zeros s % 3 = 1

def Start (s : Tape) : Prop :=
  s.head? = some (some false) ∧ 0 < zeros s.tail ∧ zeros s.tail % 3 = 0 ∧ none ∈ s

def Mark (t : Tape) : Prop := t.head? = some none

def lead : Tape → ℕ
  | some true :: s => lead s + 1
  | _ => 0

def skip : Tape → Tape
  | some true :: s => skip s
  | s => s.tail

/-- The natural number represented by one of the next three blocks. -/
def entry (s : Tape) (k : Fin 3) := lead (skip^[k.val] s.tail)

def InBounds (s u : Tape) (k : Fin 3) : Prop := entry s k / 2 < lead u

def Hit (s t : Tape) (k : Fin 3) : Prop :=
  t.tail[entry s k / 2]? = some (some (decide (entry s k % 2 = 1)))

def ClauseOK (s u t : Tape) : Prop :=
  (∀ k, InBounds s u k) ∧ ∃ k, Hit s t k

/-- Check every suffix beginning at a clause marker. -/
def Accept (u : Tape) : Prop :=
  Shape u ∧ ∀ s : Tape, s <:+ u → Start s →
    ∃ t : Tape, t <:+ u ∧ Mark t ∧ ClauseOK s u t

end NeuralCodes.Cook.Cert
