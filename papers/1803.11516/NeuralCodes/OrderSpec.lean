module

public import NeuralCodes.Decide

/-!
# Ordered certificates for collapsibility

Each row lists a free pair or records the final vertex. The lower face of an earlier
pair can have no coface in any later row.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

abbrev Entry (ι : Type) := Finset ι × Finset ι

variable {ι : Type}

/-- A strict pair or a single vertex written twice. -/
def OK (p : Entry ι) : Prop := p.1 ⊂ p.2 ∨ (p.1 = p.2 ∧ p.1.card = 1)

/-- A pair in an earlier row can be removed while the later row survives. -/
def Before (p q : Entry ι) : Prop := p.1 ≠ p.2 ∧ ¬ p.1 ⊆ q.1 ∧ ¬ p.1 ⊆ q.2

/-- The rows list the faces, end with a vertex and respect the order of removal. -/
def Valid (F : Finset (Finset ι)) (L : List (Entry ι)) : Prop :=
  (∀ p ∈ L, OK p ∧ p.1 ∈ F ∧ p.2 ∈ F) ∧
  (∀ σ ∈ F, ∃ p ∈ L, σ = p.1 ∨ σ = p.2) ∧
  (∃ p ∈ L, p.1 = p.2) ∧ L.Pairwise Before

end NeuralCodes.OrderCert
