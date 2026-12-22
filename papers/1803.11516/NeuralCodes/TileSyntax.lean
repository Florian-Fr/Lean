module

public import NeuralCodes.TileCNF
public import NeuralCodes.BinaryReduction
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The clauses of a square tableau

Cell variables are numbered in row order, with a fixed block for each cell. Two more lists
at each site impose the horizontal and vertical conditions at the next site, if present.
-/

@[expose] public section

noncomputable section

namespace NeuralCodes.Cook

variable {T : Type} [Fintype T] {s : ℕ}

/-- Variable number for a local tag at site `(i,j)`. -/
def cellVar {B : Type} [Fintype B] (i j : Fin s) (b : B) : Fin (s * s * Fintype.card B) :=
  finProdFinEquiv (finProdFinEquiv (i, j), Fintype.equivFin B b)

/-- Relabel a clause, preserving all signs. -/
def ren {V W : Type} (f : V → W) (c : Clause V) : Clause W :=
  fun k => (f (c k).1, (c k).2)

/-- Conditions on a single cell. -/
def localList (R : System T) (w : List Bool) (i j : Fin s) :=
  (siteCNF R (decide (i.val = 0)) (decide (i.val + 1 = s))
    (decide (j.val = 0)) (decide (j.val + 1 = s)) w[j.val]?).map (ren (cellVar i j))

/-- Horizontal adjacency. -/
def across (R : System T) (i j k : Fin s) :=
  if j.val + 1 = k.val then (pairCNF R.horiz).map
    (ren (fun p => if p.1 then cellVar i k p.2 else cellVar i j p.2)) else []

/-- Vertical adjacency. -/
def downList (R : System T) (i j k : Fin s) :=
  if i.val + 1 = k.val then (pairCNF R.vert).map
    (ren (fun p => if p.1 then cellVar k j p.2 else cellVar i j p.2)) else []

/-- List all the clauses, including the two sets of neighbor constraints. -/
def gridList (R : System T) (w : List Bool) (s : ℕ) :=
  (List.finRange s).flatMap fun i => (List.finRange s).flatMap fun j =>
    localList R w i j ++ (List.finRange s).flatMap fun k => across R i j k ++ downList R i j k

/-- A formula with a fixed number of variables per site. -/
def gridInstance (R : System T) (w : List Bool) (s : ℕ) : SAT.Instance :=
  ⟨s * s * Fintype.card (Tag T), (gridList R w s).length, (gridList R w s).get⟩

end NeuralCodes.Cook
