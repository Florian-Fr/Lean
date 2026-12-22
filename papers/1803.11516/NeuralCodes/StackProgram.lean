module

public import NeuralCodes.StackModel

/-!
# Boolean programs for the collapse verifier

A run of a subroutine records its duration, its return bit and all the final stacks.
-/

@[expose] public section

namespace NeuralCodes.Stack

structure Program (A K S : Type) where
  start : S
  step : S → (K → Option A) → (S ⊕ Bool) × (K → Op A)

variable {A K S : Type}

def Program.tick (P : Program A K S) (s : S) (x : K → List A) :
    (S ⊕ Bool) × (K → List A) :=
  let t := P.step s (fun k => (x k).head?)
  (t.1, fun k => (t.2 k).act (x k))

inductive Program.Run (P : Program A K S) :
    S → (K → List A) → ℕ → Bool → (K → List A) → Prop
  | last {s x b y} (h : P.tick s x = (.inr b, y)) : P.Run s x 1 b y
  | more {s x t z n b y} (h : P.tick s x = (.inl t, z)) (hr : P.Run t z n b y) :
      P.Run s x (n + 1) b y

end NeuralCodes.Stack
