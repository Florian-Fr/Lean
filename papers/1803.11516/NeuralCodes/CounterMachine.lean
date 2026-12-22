module

public import NeuralCodes.CounterCmd

/-!
# Finite control for counter programs

A branch tests zero and subtracts one in the positive case. Halting states
are fixed points so the same transition function can be iterated for any time bound.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Function

inductive Instr (Q : Type)
  | halt
  | jump (q : Q)
  | inc (i : ℕ) (q : Q)
  | branch (i : ℕ) (zero pos : Q)

variable {Q : Type}

def next (prog : Q → Instr Q) (x : Q × Store) : Q × Store :=
  match prog x.1 with
  | .halt => x
  | .jump q => (q, x.2)
  | .inc i q => (q, update x.2 i (x.2 i + 1))
  | .branch i a b =>
    if x.2 i = 0 then (a, x.2) else (b, update x.2 i (x.2 i - 1))

def Stops (prog : Q → Instr Q) (q : Q) (s : Store) : Prop :=
  ∃ n : ℕ, prog ((next prog)^[n] (q, s)).1 = .halt

end NeuralCodes.Counter
