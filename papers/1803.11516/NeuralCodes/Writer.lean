module

public import NeuralCodes.StackTest

/-!
# Polynomial time output programs

A program emits a list by pushing its symbols from left to right onto a separate stack.
It preserves all cursors and any previous output. Its running time bound is independent
of the previous output.
-/

@[expose] public section

namespace NeuralCodes.Stack

variable {A I : Type}

/-- A stack for output in addition to the stacks of the suffix tests. -/
def outBuf (x u : I → List A) (z : List A) : Option (Keys I) → List A
  | none => z
  | some k => buf x u k

/-- Output programs may assume that the prefix stacks specified by `R` are empty. -/
def Prints (R : I → Prop) (f : (I → List A) → List A) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (P : Program A (Option (Keys I)) S) (p : Polynomial ℕ),
    ∀ (x u : I → List A) (m : ℕ), (∀ i, R i → u i = []) → (∀ i, (x i).length ≤ m) →
      ∀ z : List A, ∃ n b, n ≤ p.eval m ∧ P.Run P.start (outBuf x u z) n b
        (outBuf x u ((f x).reverse ++ z))

end NeuralCodes.Stack
