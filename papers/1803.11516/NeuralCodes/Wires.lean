module

public import NeuralCodes.Network

/-!
# Incidence of formula gates

An input of a disjunction is covered by its own gate and by exactly one other gate.
Both disjunctions are binary. The second uses the first disjunction as its left input.
-/

@[expose] public section

namespace NeuralCodes.SAT

open Vertex Finset

variable {m n : ℕ}

/-- The gate reading a literal. -/
def reader (l : Fin m × Bool) : Gate m n := .lit l.1 l.2

/-- The other gate covering a binary input. -/
def source (φ : Formula m n) (j : Fin n) (first b : Bool) : Gate m n :=
  if first then reader (φ j (if b then 0 else 1))
  else if b then .orGate j true else reader (φ j 2)

/-- Edges that may initiate a collapse of the gate. -/
def Port (g : Gate m n) : Wire m n → Prop
  | .sig i b => g = .lit i b
  | .input j f _ => g = .orGate j f
  | .stop => g = .finish
  | _ => False

/-- Boundary edges of a gate, including those traversed more than once. -/
def Uses (φ : Formula m n) (g : Gate m n) : Wire m n → Prop
  | .axis => True
  | .leg _ _ | .base _ | .tail => g = .finish
  | .sig i b | .path i b | .stem i b => g = .lit i b
  | .input j f b => g = .orGate j f ∨ g = source φ j f b
  | .stop => g = .finish ∨ ∃ j, g = .orGate j false

theorem Port.uses {g : Gate m n} {w : Wire m n} (h : Port g w) (φ : Formula m n) :
    Uses φ g w := by
  cases w <;> simp_all [Port, Uses]

/-- The left input of the second disjunction is true. -/
def early (φ : Formula m n) (x : Fin m → Bool) (j : Fin n) : Bool :=
  decide (x (φ j 0).1 = (φ j 0).2 ∨ x (φ j 1).1 = (φ j 1).2)

/-- A chosen port at each binary gate. -/
def pick (φ : Formula m n) (x : Fin m → Bool) (j : Fin n) (f : Bool) : Bool :=
  if f then decide (x (φ j 0).1 = (φ j 0).2) else early φ x j

/-- The gate is removed along this edge. -/
def cut (φ : Formula m n) (x : Fin m → Bool) : Gate m n → Wire m n
  | .lit i b => .sig i b
  | .orGate j f => .input j f (pick φ x j f)
  | .finish => .stop

theorem cut_port (φ : Formula m n) (x : Fin m → Bool) (g : Gate m n) :
    Port g (cut φ x g) := by
  cases g <;> rfl

/-- The final graph retains just one edge incident to each binary gate vertex. -/
def Keep (φ : Formula m n) (x : Fin m → Bool) : Wire m n → Prop
  | .base _ | .sig _ _ | .stop => False
  | .input j f b => b ≠ pick φ x j f
  | _ => True

theorem edge_card (w : Wire m n) : (edge w).card = 2 := by
  cases w <;> apply card_pair <;> simp

theorem edge_public (w : Wire m n) (g : Gate m n) (k : ℕ) : inside g k ∉ edge w := by
  cases w <;> simp [edge]

private theorem pair_order {V : Type} [DecidableEq V] {a b c d : V}
    (h : ({a, b} : Finset V) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset V) := h ▸ mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset V) := by rw [← h]; simp
  have hc : c ∈ ({a, b} : Finset V) := h.symm ▸ mem_insert_self c {d}
  have hd : d ∈ ({a, b} : Finset V) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at *
  grind

set_option maxHeartbeats 600000 in
theorem edge_injective : Function.Injective (edge (m := m) (n := n)) := by
  intro x y h
  cases x <;> cases y <;> have hp := pair_order h <;> simp_all [edge]

end NeuralCodes.SAT
