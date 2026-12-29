module

public import TopComb.BigradedReduction.Arithmetic
public import TopComb.BigradedReduction.Scan
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-!
# Coefficient tables for Figure 6

The input formulas only copy coefficients and insert constants. The output
formulas use the positions assigned by the grade scans.
-/

@[expose] public section

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K]


namespace Tables

variable {n a b : ℕ}

/-- Addresses in the pair of square matrices, the first for E and the second for D. -/
abbrev Addr (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- Cells of the block boundary, including the extra row and column. -/
abbrev Slot (n : ℕ) := Fin n ⊕ Option (Fin n)

/-- Load from the two matrices by address. -/
def load (E D : Matrix (Fin n) (Fin n) K) : Addr n → K
  | .inl (i,j) => E i j
  | .inr (i,j) => D i j

/-- A single read or constant per coefficient of the input boundary. -/
def encode : Slot n → Slot n → Formula (Addr n)
  | .inl i, .inl j => if i = j then .one else .zero
  | .inl i, .inr (some j) => .read (.inr (i,j))
  | .inr (some i), .inl j => .read (.inl (i,j))
  | .inr none, .inr _ => .one
  | .inr (some _), .inr none => .one
  | _, _ => .zero

theorem encode_spec (i j : Slot n) (x : Addr n → K) :
    (encode i j).valid x ∧ (encode i j).work = 1 := by
  rcases i with (i|_|i) <;> rcases j with (j|_|j) <;>
    simp [encode,Formula.valid,Formula.work]
  split <;> exact ⟨trivial,rfl⟩

theorem encode_cost (n : ℕ) : Formula.cost (encode (n := n)) = (2*n+1)^2 := by
  have h (i j : Slot n) : (encode i j).work = 1 := by
    rcases i with (i|_|i) <;> rcases j with (j|_|j) <;> simp [encode,Formula.work]
    split <;> rfl
  rw [Formula.cost_eq _ h]
  simp [Slot, sq, two_mul, add_assoc]

/-- Read a solver coefficient using the stored positions. A missing position
returns zero. The correctness proof shows that all positions are present. -/
def lookup (A : Matrix (Fin a) (Fin b) K) : Option (Fin a) × Option (Fin b) → K
  | (some i, some j) => A i j
  | _ => 0

/-- Postprocessing formulas for arbitrary positions of the two distinguished grades. -/
def decode (r : Option (Fin n) → Option (Fin a)) (c : Option (Fin n) → Option (Fin b))
    (i j : Fin n) : Formula (Option (Fin a) × Option (Fin b)) :=
  Formula.ratio (r (some i)) (r none) (c (some j)) (c none)

theorem decode_cost (r : Option (Fin n) → Option (Fin a)) (c : Option (Fin n) → Option (Fin b)) :
    Formula.cost (decode r c) = 8*n^2 := by
  rw [Formula.cost_eq _ (fun i j => show (decode r c i j).work = 8 from rfl)]
  simp [sq, mul_comm]

end Tables

end TopComb.BigradedReduction
