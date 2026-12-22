module

public import NeuralCodes.Network
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Pairing

/-!
# Numbering the vertices of a formula complex

A numeric key distinguishes all vertex names, including private vertices of the disks.
Sorting a finite set by this key gives consecutive labels for precisely the vertices in the set.
-/

@[expose] public section

namespace NeuralCodes.SAT

variable {m n : ℕ}

/-- Numeric key for a gate inside the name of a private vertex. -/
def gateKey : Gate m n → ℕ
  | .lit i b => Nat.pair 0 (Nat.pair i.val b.toNat)
  | .orGate j b => Nat.pair 1 (Nat.pair j.val b.toNat)
  | .finish => Nat.pair 2 0

/-- Pair the constructor index with the codes of the vertex parameters. -/
def vertexKey : Vertex m n → ℕ
  | .pole b => Nat.pair 0 b.toNat
  | .foot i b => Nat.pair 1 (Nat.pair i.val b.toNat)
  | .tip i b => Nat.pair 2 (Nat.pair i.val b.toNat)
  | .aux i b => Nat.pair 3 (Nat.pair i.val b.toNat)
  | .node j b => Nat.pair 4 (Nat.pair j.val b.toNat)
  | .last => Nat.pair 5 0
  | .inside g k => Nat.pair 6 (Nat.pair (gateKey g) k)

private theorem bit_inj {a b : Bool} : a.toNat = b.toNat ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem gateKey_inj {g g' : Gate m n} : gateKey g = gateKey g' ↔ g = g' := by
  cases g <;> cases g' <;> simp [gateKey, Nat.pair_eq_pair, Fin.val_inj, bit_inj]

theorem vertexKey_injective : Function.Injective (vertexKey (m := m) (n := n)) := by
  intro x y
  cases x <;> cases y <;> simp [vertexKey, Nat.pair_eq_pair, Fin.val_inj, bit_inj, gateKey_inj]

local instance keyOrder : LinearOrder (Vertex m n) :=
  LinearOrder.lift' vertexKey vertexKey_injective

/-- Enumerate a finite set of vertices without repetition by increasing numeric key. -/
def label (s : Finset (Vertex m n)) : Fin s.card ↪ Vertex m n :=
  (s.orderEmbOfFin rfl).toEmbedding

theorem label_mem (s : Finset (Vertex m n)) (i : Fin s.card) : label s i ∈ s :=
  s.orderEmbOfFin_mem rfl i

theorem label_surj {s : Finset (Vertex m n)} {v : Vertex m n} (h : v ∈ s) :
    ∃ i, label s i = v := by
  change v ∈ Set.range (s.orderEmbOfFin rfl)
  exact (s.range_orderEmbOfFin rfl).symm ▸ h

end NeuralCodes.SAT
