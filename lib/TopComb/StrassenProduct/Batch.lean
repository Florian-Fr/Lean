module

public import TopComb.StrassenProduct.Accounting

/-!
# Block elimination by seven-product multiplication

A tile call gathers coordinates and applies the recursive program.
The q computed blocks supply both the new columns and their charge.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.StrassenProduct

open TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- Execute the square product on a single row block. -/
def tileProgram (d : ℕ) (p : Panel ι W) (l : List (V × W)) (z : ℕ) :=
  program d (left B (2^d) z p) (right B (2^d) p l)

theorem tileProgram_eq (d : ℕ) (p : Panel ι W) (l : List (V × W)) (z : ℕ) :
    tileProgram B d p l z = (products B (2^d) p l z, arithmetic d) := by
  rw [tileProgram,program_pair,product_eq]
  rfl

/-- Execute the q products. Gather, load, read back and subtract
at most one scalar per entry for each step. -/
def process (d q : ℕ) (p : Panel ι W) (l : List (V × W)) : List (V × W) × ℕ :=
  let D : Fin q → Charged k (2^d) := fun z => tileProgram B d p l z.val
  (List.ofFn fun j : Fin l.length =>
    (l[j.val].1,l[j.val].2 - column B (2^d) q (fun z => (D z).1) j.val),
   4*q*(2^d)^2 + ∑ z, (D z).2)

theorem process_eq (d q : ℕ) (p : Panel ι W) (l : List (V × W)) :
    process B d q p l = (batch B (2^d) q p l, expense (Bill.tile (2^d) q)) := by
  simp only [process,tileProgram_eq,batch,expense_tile,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]

end TopComb.StrassenProduct
