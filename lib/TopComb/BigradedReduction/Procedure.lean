module

public import TopComb.BigradedReduction.Construction
public import TopComb.BigradedReduction.Tables
public import TopComb.BigradedReduction.Growth

/-!
# A one-call procedure for matrix multiplication

The solver sees the two-term complex of Theorem 17 of arXiv:2612.05934.
Its reply carries both lists of grades, in arbitrary order. The procedure
materializes the tables of positions once and uses them for every quotient
in the reconstruction. Its charge is the number of coefficient instructions,
grade loads and grade comparisons, plus the cost of the solver. A grade
occupies two coordinates and depends only on the size and index.
-/

@[expose] public section

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K]


variable {n : ℕ}

open Tables

theorem encode_eq (E D : Matrix (Fin n) (Fin n) K) :
    Formula.table (load E D) encode = (input E D).mat := by
  ext i j
  rcases i with (i|_|i) <;> rcases j with (j|_|j) <;>
    simp [input, blocks, Blocks.boundary, Formula.table, encode, Formula.eval, load,
      Matrix.one_apply]
  split <;> rfl

/-- The query constructed by the coefficient loads. -/
def query (E D : Matrix (Fin n) (Fin n) K) : Boundary K (Index n) (Index n) where
  row := (input E D).row
  rel := (input E D).rel
  mat := Formula.table (load E D) encode
  graded := by rw [encode_eq]; exact (input E D).graded

theorem query_eq (E D : Matrix (Fin n) (Fin n) K) : query E D = input E D := by
  unfold query
  simp only [encode_eq]

/-- A rectangular answer, with work charged by the presentation procedure. -/
structure Reply (K : Type u) [Field K] where
  /-- Number of generators in the returned presentation. -/
  rows : ℕ
  /-- Number of relations in the returned presentation. -/
  cols : ℕ
  /-- Presentation matrix with its row and column grades. -/
  data : Boundary K (Fin rows) (Fin cols)
  /-- Work charged for this call to the presentation solver. -/
  steps : ℕ

/-- Only square boundaries followed by zero are queried. -/
abbrev Solver (K : Type u) [Field K] :=
  ∀ {I : Type} [Fintype I], Boundary K I I → Reply K

/-- A time guarantee for a solver on two-term complexes. -/
def Solves (solve : Solver K) (T : ℕ → ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (P : Boundary K I I),
    Nonempty ((solve P).data.Presentation P.homology) ∧
      (solve P).data.Minimal ∧ (solve P).steps ≤ T (Fintype.card I)

namespace Reply

variable (n) (A : Reply K)

/-- Formula table of the reconstructed matrix, using only the reply. -/
def formulas : Fin n → Fin n → Formula (Option (Fin A.rows) × Option (Fin A.cols)) :=
  decode (Scan.positions A.data.row rowGrade) (Scan.positions A.data.rel colGrade)

/-- Recovered coefficient matrix. -/
def product : Matrix (Fin n) (Fin n) K :=
  Formula.table (lookup A.data.mat) (A.formulas n)

/-- Work of a query followed by grade matching and reconstruction. -/
def time : ℕ :=
  A.steps + (Formula.cost (encode (n := n)) + 2 * Fintype.card (Index n) +
    2 * Fintype.card (Vertex n) +
    Scan.cost A.data.row (rowGrade (n := n)) + Scan.cost A.data.rel (colGrade (n := n)) +
    Formula.cost (A.formulas n))

theorem time_le (hr : A.rows = n+1) (hc : A.cols = n+1) :
    A.time n ≤ A.steps + overhead n := by
  have h := Scan.cost_le A.data.row (rowGrade (n := n))
  have k := Scan.cost_le A.data.rel (colGrade (n := n))
  conv_rhs at h => rw [hr,card_vertex]
  conv_rhs at k => rw [hc,card_vertex]
  unfold time formulas overhead
  rw [encode_cost, card_index, card_vertex, decode_cost]
  rw [sq (n + 1)]
  omega

end Reply

/-- One presentation query for positive sizes. Size zero requires no query. -/
def multiply (solve : Solver K) (E D : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K × ℕ :=
  if n = 0 then (0,0) else
    let A := solve (query E D)
    (A.product n,A.time n)

end TopComb.BigradedReduction
