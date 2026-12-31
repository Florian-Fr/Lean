module

public import TopComb.ProductCircuits.Schoolbook

/-!
# Minimum size of a square multiplication circuit

The input is the pair of matrices. A circuit must produce every
entry of their product on this whole input space. The minimum gate
count is attained and bounded explicitly on dyadic orders.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.StrassenProduct
open scoped Classical


namespace TopComb.ProductCircuits

/-- The circuit produces all entries of the matrix product from the
entries of its two arguments. -/
def Square (k : Type) [Field k] (b t : ℕ) : Prop :=
  let A : Tile k b × Tile k b → Tile k b := Prod.fst
  let B : Tile k b × Tile k b → Tile k b := Prod.snd
  Circuit (wires A ∪ wires B) (wires (A * B)) t

variable (k : Type) [Field k]

theorem exists_size (b : ℕ) : ∃ t, Square k b t :=
  ⟨2*b*b^2,schoolbook Prod.fst Prod.snd⟩

/-- Smallest number of scalar field operations in a circuit for
multiplying two square matrices of side b. -/
def price (b : ℕ) := Nat.find (exists_size k b)

theorem spec_at (b : ℕ) : Square k b (price k b) :=
  Nat.find_spec (exists_size k b)

theorem least (b t : ℕ) (h : Square k b t) : price k b ≤ t :=
  Nat.find_min' (exists_size k b) h

theorem price_cubic (b : ℕ) : price k b ≤ 2*b*b^2 :=
  least k b _ (schoolbook Prod.fst Prod.snd)

theorem spec (d : ℕ) : Square k (2^d) (price k (2^d)) := spec_at k _

theorem price_le (d : ℕ) :
    price k (2^d) ≤ StrassenProduct.arithmetic d :=
  least k _ _ (seven d Prod.fst Prod.snd)

end TopComb.ProductCircuits
