module

public import NeuralCodes.Rule
public import NeuralCodes.CounterMachine
public import NeuralCodes.CounterPrimes

/-!
# Counter instructions as arithmetic transitions

The exponent of the prime of a register records its contents. The arithmetic machine
moves one unit to the right in a halting state, so that all integer positions in that
state are equivalent under the symmetric closure of its transitions.
-/

@[expose] public section

namespace NeuralCodes.Counter

variable {Q : Type}

noncomputable def tick (prog : Q → Instr Q) (x : Q × ℤ) : Q × ℤ :=
  match prog x.1 with
  | .halt => (x.1, x.2 + 1)
  | .jump q => (q, x.2)
  | .inc i q => (q, (prime i : ℤ) * x.2)
  | .branch i a b =>
    if x.2 % (prime i : ℤ) = 0 then (b, x.2 / (prime i : ℤ)) else (a, x.2)

/-- Reaching a halting label, irrespective of the final position. -/
def Finishes (prog : Q → Instr Q) (q : Q) (x : ℤ) : Prop :=
  ∃ n : ℕ, prog ((tick prog)^[n] (q, x)).1 = .halt

end NeuralCodes.Counter
