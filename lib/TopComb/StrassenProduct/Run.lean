module

public import TopComb.StrassenProduct.Batch

/-!
# Divide-and-conquer reduction without primitive square products

The scan uses the seven-product program twice at every internal node.
Another invocation between the two scans handles the inherited pivots.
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

/-- The pivot panel and the selected columns, together with the
total including all the arithmetic inside matrix multiplication. -/
structure Counted (ι V W : Type u) where
  /-- Panel used for subsequent batches. -/
  panel : Panel ι W
  /-- Original labels selected by the scan. -/
  kept : Set V
  /-- Work units. -/
  units : ℕ

/-- Expand every call on a bill. -/
def pay (x : Output ι V W) : Counted ι V W := ⟨x.panel,x.kept,expense x.bill⟩

/-- Use the scalar pivot routine at a leaf. All other calls are to the
recursive scan or to a batch of Strassen products. -/
def execute : ℕ → ℕ → List (V × W) → Counted ι V W
  | 0,q,l => pay (solve B 0 q l)
  | d+1,q,l =>
    let e := execute d (2*q) (l.drop (2^d))
    let u := process B d (2*q) e.panel (l.take (2^d))
    let a := execute d (2*q) u.1
    let v := process B d (2*q) a.panel e.panel
    ⟨v.1 ++ a.panel, e.kept ∪ a.kept, e.units+a.units+(u.2+v.2)+(4*2^d+1)⟩

theorem execute_eq (d q : ℕ) (l : List (V × W)) :
    execute B d q l = pay (solve B d q l) := by
  induction d generalizing q l with
  | zero => rfl
  | succ d ih =>
    rw [execute,solve]
    simp only [ih,process_eq,pay,FastReduction.join,expense_node]

variable [AddCommGroup V] [Module k V] (f : V →ₗ[k] W)
open TopComb.TowerAlgorithm.Elimination

/-- The two scans at a grade, with the extra batch between them. -/
def passes (d : ℕ) (l m : List V) : Set V × ℕ :=
  let x := execute B d 1 (feed B f [] l)
  let z := process B d 1 x.panel (feed B f [] m)
  let y := execute B d 1 z.1
  (y.kept,x.units+y.units+z.2)

theorem passes_eq (d : ℕ) (l m : List V) :
    passes B f d l m = ((two B f d l m).1, expense (two B f d l m).2) := by
  simp only [passes,two,execute_eq,process_eq,pay,expense_plus]

end TopComb.StrassenProduct
