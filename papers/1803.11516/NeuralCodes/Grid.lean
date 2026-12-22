module

public import NeuralCodes.CodeComplex

/-!
# Finite grid witnesses for contractibility

Normalize each ray by its largest coordinate. On a sufficiently fine grid on this
polyhedron times the unit interval, a null homotopy can be represented by vertex
labels. Labels in a neighborhood span a face together.
-/

@[expose] public section

namespace NeuralCodes.Grid

variable {n m : ℕ}

abbrev Complex (n : ℕ) := PreAbstractSimplicialComplex (Fin n)

/-- The cubical realization, with the largest coordinate equal to one. -/
def cube (K : Complex n) : Set (E n) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∃ i, x i = 1) ∧ posSet x ∈ K}

def supp (q : Fin n → Fin (m + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < (q i).val

abbrev Node (K : Complex n) (m : ℕ) :=
  {q : Fin n → Fin (m + 1) // (∃ i, q i = Fin.last m) ∧ supp q ∈ K}

noncomputable instance (K : Complex n) (m : ℕ) : Fintype (Node K m) := by
  classical
  unfold Node
  infer_instance

def close (a b : ℕ) : Prop := a ≤ b + 2 ∧ b ≤ a + 2

def near {K : Complex n} (q r : Node K m) : Prop :=
  ∀ i, close (q.val i).val (r.val i).val

/-- The labels start in the support of each node, end at a fixed vertex,
and form faces on neighboring space-time nodes. -/
def Witness (K : Complex n) (m : ℕ) : Prop :=
  0 < m ∧ ∃ (v : Fin n) (f : Node K m → Fin (m+1) → Fin n),
    {v} ∈ K ∧
    (∀ q, f q 0 ∈ supp q.val) ∧
    (∀ q, f q (Fin.last m) = v) ∧
    ∀ q (t : Fin (m+1)), ∃ σ ∈ K, ∀ r (u : Fin (m+1)), near q r → close t.val u.val → f r u ∈ σ

end NeuralCodes.Grid
