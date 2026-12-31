module

public import TopComb.FastReduction.Batch

/-!
# Divide-and-conquer ordered reduction

Split the columns into two lists of bounded width. Reduce the earlier
columns first. Their pivot panel eliminates their contribution in the
later columns in a batch. A second batch folds the later pivots into
the earlier panel. The list order follows TowerBases.greedy.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- Scalar, indexing and copy charges, and the list of square orders. -/
structure Bill where
  /-- Operations other than square multiplication. -/
  scalar : ℕ
  /-- One entry per matrix multiplication. -/
  calls : List ℕ

namespace Bill

/-- Sequential composition. -/
def plus (x y : Bill) := Bill.mk (x.scalar + y.scalar) (x.calls ++ y.calls)

/-- Allocate q square products. Each tile allows one unit per entry
for each of gathering, loading, reading back and subtracting. -/
def tile (b q : ℕ) := Bill.mk (4*q*b^2) (List.replicate q b)

/-- In addition to the two batches, charge for the two input slices,
joining the two lists and a branch test. -/
def node (x y : Bill) (b q : ℕ) :=
  ((x.plus y).plus ((tile b (2*q)).plus (tile b (2*q)))).plus ⟨4*b+1,[]⟩

end Bill

/-- A rank-profile scan returns the panel, the accepted labels, and the charges. -/
structure Output (ι V W : Type u) where
  /-- Panel used by the enclosing block. -/
  panel : Panel ι W
  /-- Original labels selected by the scan. -/
  kept : Set V
  /-- Charges incurred by the two subcalls and the node. -/
  bill : Bill

/-- Reduce one column. The scalar cost includes the actual row probes,
one branch, and at most one inversion and one scaling per row. -/
def single (x : V) (y : W) : Output ι V W :=
  let r := Elimination.locate B y (Elimination.rows ι)
  match r.1 with
  | none => ⟨[],∅,⟨r.2 + 1,[]⟩⟩
  | some i => ⟨[Elimination.normalized B i y],{x},⟨r.2 + 2 + Nat.card ι,[]⟩⟩

/-- Assemble the two reductions by applying the second panel to the first. -/
def join (b q : ℕ) (e l : Output ι V W) : Output ι V W :=
  ⟨batch B b (2*q) l.panel e.panel ++ l.panel, e.kept ∪ l.kept, Bill.node e.bill l.bill b q⟩

/-- At depth d the input has at most 2^d columns and q blocks of that
many rows. Empty sublists need no extra input columns. -/
def solve : ℕ → ℕ → List (V × W) → Output ι V W
  | 0, _, [] => ⟨[],∅,⟨1,[]⟩⟩
  | 0, _, (x,y)::_ => single B x y
  | d+1, q, l =>
    let b := 2^d
    let e := solve d (2*q) (l.drop b)
    let u := batch B b (2*q) e.panel (l.take b)
    join B b q e (solve d (2*q) u)

theorem width (d q : ℕ) (l : List (V × W)) :
    (solve B d q l).panel.length ≤ 2^d := by
  induction d generalizing q l with
  | zero =>
    cases l with
    | nil => simp [solve]
    | cons a _ =>
      rcases a with ⟨x,y⟩
      rw [solve,single]
      split <;> simp
  | succ d ih =>
    rw [solve,join,List.length_append,pow_succ,mul_two]
    rw [batch,List.length_ofFn]
    exact Nat.add_le_add (ih _ _) (ih _ _)

end TopComb.FastReduction
