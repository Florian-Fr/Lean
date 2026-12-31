module

public import TopComb.TowerAncestry.Principal

/-!
# Copying the principal matrices from the graded entries

Store the sparse second differential by global row label and fill a
zeroed buffer once per column. Restrict the resulting array to the
selected indices. Naturality identifies every copied entry with the
corresponding coordinate of the column used by the pivot routine.
-/

@[expose] public section

noncomputable section

open Finset TopComb.TowerScatter TopComb.TowerWork TopComb.TowerOrder
open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.TowerAncestry

variable {P : Type u} [PartialOrder P] [Fintype P] {k : Type} [Field k]
    {X : Diagram P k} (D : Hasse P) (A : Presentation X) (s : P)

/-- The coefficient in the graded second differential, at the birth of
the column. -/
def entry (i : A.F.grade.Labels) (j : A.R.rel.Labels) : k :=
  A.R.rel.columns.coord (A.F.grade.birth i) j
    (((A.F.relRel ≫ incl A.R.p).app _).hom (initial A.F.grade i))

/-- Sparse records of RelRel. Each record stores a row label and a scalar. -/
def sparse (i : A.F.grade.Labels) : List (A.R.rel.Labels × k) :=
  have := A.R.rel.finite
  ((Elimination.rows A.R.rel.Labels).filter fun j => entry A i j ≠ 0).map
    (fun j => (j, entry A i j))

/-- Write each sparse record into the zeroed buffer, charging a record
read and a scalar write. Allocation is counted separately. -/
def expand {ι : Type u} : List (ι × k) → (ι → k) × ℕ
  | [] => (fun _ => 0, 0)
  | (j,x) :: L =>
    let q := expand L
    (Function.update q.1 j x, q.2 + 2)

theorem expand_count {ι : Type u} (L : List (ι × k)) : (expand L).2 = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [expand, ih, Nat.mul_add]

theorem expand_map {ι : Type u} (f : ι → k) (L : List ι) (j : ι) :
    (expand (L.map fun i => (i, f i))).1 j = if j ∈ L then f j else 0 := by
  induction L with
  | nil => simp [expand]
  | cons i L ih =>
    by_cases hj : j = i
    · subst j
      simp [expand]
    simp [expand, hj, ih]

theorem expand_sparse (i : A.F.grade.Labels) (j : A.R.rel.Labels) :
    (expand (sparse A i)).1 j = entry A i j := by
  have := A.R.rel.finite
  rw [sparse, expand_map]
  by_cases h : entry A i j = 0 <;> simp [h, Elimination.rows]

theorem sparse_length (i : A.F.grade.Labels) : (sparse A i).length ≤ Nat.card A.R.rel.Labels := by
  have := A.R.rel.finite
  rw [sparse, List.length_map]
  exact (List.length_filter_le _ _).trans_eq Elimination.rows_length

/-- One column of the output, in the selected row order. -/
def copy (i : A.F.grade.Labels) := (active D A s).map (expand (sparse A i)).1

/-- Read the same coordinates from a vector in the kernel. -/
def coords (v : (ker A.R.p).obj s) :=
  (rowIds D A s).map fun j => (A.R.rel.columns.basis s).coord j (((incl A.R.p).app s).hom v)

theorem entry_at (i : A.F.grade.Labels) (hi : A.F.grade.birth i ≤ s)
    (j : Elimination.RowIndex A s) :
    entry A i j.val =
      (A.R.rel.columns.basis s).coord j (((A.F.relRel ≫ incl A.R.p).app s).hom
        (A.F.grade.columns.basis s ⟨i,hi⟩)) := by
  unfold entry
  rw [← A.R.rel.columns.coord_structureMap hi j.property, ← app_structureMap,
    TowerBases.initial, A.F.grade.columns.map_basis_of_mem hi i le_rfl hi,
    A.R.rel.columns.coord_of_mem j.property]

theorem copy_eq (i : A.F.grade.Labels) (hi : A.F.grade.birth i ≤ s) :
    copy D A s i = coords D A s ((A.F.relRel.app s).hom (A.F.grade.columns.basis s ⟨i,hi⟩)) := by
  unfold copy coords
  have hh : (rowIds D A s).map (fun j => (expand (sparse A i)).1 j.val) =
      (active D A s).map (expand (sparse A i)).1 := by
    rw [rowIds]
    exact List.attachWith_map_val _
  rw [← hh]
  refine List.map_congr_left ?_
  intro j _
  rw [expand_sparse]
  exact entry_at A s i hi j

theorem copy_prior :
    (prior D A s).map (copy D A s) = (inherited D A s).reverse.map (coords D A s) := by
  have hh : (colIds D A s).map (fun i => copy D A s i.val) =
      (prior D A s).map (copy D A s) := by
    rw [colIds]
    exact List.attachWith_map_val _
  rw [← hh, inherited, List.reverse_reverse, List.map_map]
  exact List.map_congr_left fun i _ => copy_eq D A s i.val i.property.le

theorem copy_block :
    (block A s).map (copy D A s) = (A.F.cycleList s).reverse.map (coords D A s) := by
  have := A.R.rel.finite
  erw [block, List.map_map, Forest.cycleList, ← List.map_reverse, List.map_map]
  refine List.map_congr_left ?_
  intro e _
  exact (copy_eq D A s ⟨s,e⟩ le_rfl).trans (congrArg (coords D A s) (A.F.relRel_column s e))

/-- Dense columns of the principal matrix in visit order. -/
def matrix := (columns D A s).map (copy D A s)

/-- Copying the graded matrix yields the coordinate lists of the two
passes, with every inherited column visited before every current column. -/
theorem matrix_eq :
    matrix D A s =
      ((inherited D A s).reverse ++ (A.F.cycleList s).reverse).map (coords D A s) := by
  rw [matrix, columns_split, List.map_append, List.map_append, copy_prior, copy_block]

end TopComb.TowerAncestry
