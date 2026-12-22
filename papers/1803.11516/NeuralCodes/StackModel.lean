module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.Sum

/-!
# Synchronous stack operations for incidence table verification

A finite controller reads the top symbols and picks at most one operation per stack.
A transition may write the result and halt in the same step.
-/

@[expose] public section

namespace NeuralCodes.Stack

inductive Op (A : Type)
  | stay
  | pop
  | push (a : A)

variable {A K S : Type}

def Op.act : Op A → List A → List A
  | .stay, l => l
  | .pop, l => l.tail
  | .push a, l => a :: l

structure Machine (A K S : Type) where
  step : S → (K → Option A) → Option S × (K → Op A)

def Machine.tick (M : Machine A K S) (c : Option S × (K → List A)) :
    Option S × (K → List A) :=
  match c.1 with
  | none => c
  | some s =>
    let t := M.step s (fun k => (c.2 k).head?)
    (t.1, fun k => (t.2 k).act (c.2 k))

def single [DecidableEq K] (k : K) (w : List A) : K → List A :=
  fun i => if i = k then w else []

end NeuralCodes.Stack
