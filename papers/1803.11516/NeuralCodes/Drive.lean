module

public import NeuralCodes.StackTest

/-!
# Scanning words at different rates

The main word advances at every step. The finite control decides separately which
of the other words advance by one symbol.
-/

@[expose] public section

namespace NeuralCodes.Stack

def drive {A I S : Type} (δ : S → A → (I → Option A) → S × (I → Bool)) :
    S → List A → (I → List A) → S
  | s, [], _ => s
  | s, a :: l, ys =>
    let t := δ s a (fun i => (ys i).head?)
    drive δ t.1 l (fun i => if t.2 i then (ys i).tail else ys i)

end NeuralCodes.Stack
