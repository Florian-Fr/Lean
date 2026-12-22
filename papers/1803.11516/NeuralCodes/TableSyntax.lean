module

public import NeuralCodes.OrderTape
public import NeuralCodes.PolynomialReduction

/-!
# Syntax of the incidence table on the paired input

The final input delimiter immediately precedes the certificate marker. Every other
input marker must introduce a row of the first row's width containing a set bit.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

def boundary (s : Word) : Prop :=
  s.head? = some none ∧ s.tail.head? = some (some none)

def shape (w : Word) : Prop :=
  true ∈ track false w ∧
  (∃ s : Word, s <:+ w ∧ boundary s) ∧
  ∀ s : Word, s <:+ w → s.head? = some none →
    boundary s ∨ (true ∈ track false s ∧ (track false s).length = (track false w).length)

def closedRows (w : Word) : Prop :=
  ∀ s : Word, s <:+ w → inputRow s → (track false s).count true ≠ 1 →
    ∀ z : Word, z <:+ w → ∃ t : Word, t <:+ w ∧ inputRow t ∧
      (track false s).set z.length false = track false t

end NeuralCodes.OrderCert
