module

public import NeuralCodes.OrderTape
public import NeuralCodes.StackScan

/-!
# A bounded counter for sparse rows

The machine skips the row marker and counts down from the fixed sparsity bound.
An extra one rejects the row. A delimiter or the end of the word completes the test.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open Stack OrderCert

private abbrev Counter (k : ℕ) := Option (Fin (k + 1) ⊕ Bool)

private def step (k : ℕ) : Counter k → Option Letter → Counter k
  | none, _ => some (.inl (Fin.last k))
  | some (.inr b), _ => some (.inr b)
  | some (.inl n), some (some (some (false, _))) => some (.inl n)
  | some (.inl n), some (some (some (true, _))) =>
    if n.val = 0 then some (.inr false)
    else some (.inl ⟨n.val - 1, by omega⟩)
  | some (.inl _), _ => some (.inr true)

private def inv (k : ℕ) : Counter k → Word → Prop
  | none, w => (track false w).count true ≤ k
  | some (.inl n), w => ((bits w).map Prod.fst).count true ≤ n.val
  | some (.inr b), _ => b = true

private theorem step_inv (k : ℕ) (s : Counter k) (w : Word) :
    inv k s w ↔ inv k (step k s w.head?) w.tail := by
  rcases s with _ | (n | b)
  · rfl
  · rcases w with _ | ⟨(_ | (_ | ⟨(_ | _), _⟩)), _⟩ <;> simp [step, inv, bits]
    by_cases h : n = 0
    · simp [h]
    simp [h]
    have hn : n.val ≠ 0 := fun h0 => h (Fin.ext h0)
    omega
  · rfl

/-- For each fixed bound, test sparsity of the first track at the selected cursor. -/
theorem test_sparse {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (i : I) :
    Tests (fun _ => False) (fun x : I → Word => (track false (x i)).count true ≤ k) :=
  tests_invariant (none : Counter k) (fun s h => step k s (h i))
    (fun s x => inv k s (x i)) (fun s x _ => step_inv k s (x i))

end NeuralCodes.LinkCert
