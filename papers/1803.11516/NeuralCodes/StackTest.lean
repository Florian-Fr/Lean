module

public import NeuralCodes.StackProgram
public import Mathlib.Data.List.Infix

/-!
# Polynomial tests on suffixes at several cursors

Each cursor uses a stack for the current suffix, one for temporary storage and one
for the prefix consumed while quantifying. A test returns all the stacks unchanged.
-/

@[expose] public section

namespace NeuralCodes.Stack

abbrev Keys (I : Type) := I × Option Bool

abbrev Key := Keys Bool

variable {A S I : Type}

def buf (x u : I → List A) : Keys I → List A := fun k =>
  match k.2 with
  | none => x k.1
  | some false => []
  | some true => u k.1

/-- A tester may rely on the prefix stacks in `R` being empty. -/
def Tests (R : I → Prop) (Q : (I → List A) → Prop) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (P : Program A (Keys I) S) (p : Polynomial ℕ),
    ∀ (x u : I → List A) (m : ℕ), (∀ i, R i → u i = []) → (∀ i, (x i).length ≤ m) →
      ∃ n b, n ≤ p.eval m ∧ (b = true ↔ Q x) ∧ P.Run P.start (buf x u) n b (buf x u)

/-- Read two words in parallel, padding the shorter one with empty symbols. -/
def scan (δ : S → Option A → Option A → S) : S → List A → List A → S
  | s, [], [] => s
  | s, a :: l, [] => scan δ (δ s (some a) none) l []
  | s, [], b :: r => scan δ (δ s none (some b)) [] r
  | s, a :: l, b :: r => scan δ (δ s (some a) (some b)) l r
termination_by _ l r => l.length + r.length
decreasing_by
  all_goals simp
  omega

end NeuralCodes.Stack
