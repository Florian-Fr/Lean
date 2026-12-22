module

public import NeuralCodes.TableSyntax

/-!
# Syntax of a sparse codeword table

The first marker must start a row. A row may have no set bits, even when the
width is zero. Every row must have the first row's width and at most `k` set bits.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

def sparseShape (k : ℕ) (w : Word) : Prop :=
  ¬ boundary w ∧
  (∃ s : Word, s <:+ w ∧ boundary s) ∧
  ∀ s : Word, s <:+ w → s.head? = some none →
    boundary s ∨ ((track false s).count true ≤ k ∧
      (track false s).length = (track false w).length)

end NeuralCodes.OrderCert
