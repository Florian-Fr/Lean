module

public import TopComb.TowerWork.Assembly

/-!
# Sparse lists for graded columns

For Boundary and Lift in §4 of arXiv:2505.08755, a column is a list of
row labels available at the birth grade of the column. Repeated labels
add in the field, so pairs cancel in characteristic two.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

variable (A : Grading X) {s t : P}

/-- Row labels already born at grade `s`. -/
abbrev Row (s : P) := {j // A.birth j ≤ s}

/-- Evaluation of the row list. -/
def value (s : P) (L : List (Row A s)) : X.obj s := (L.map (A.columns.basis s)).sum

theorem value_nil (s : P) : value A s [] = 0 := rfl

theorem value_cons (j : Row A s) (L : List (Row A s)) :
    value A s (j :: L) = A.columns.basis s j + value A s L := by
  rw [value,List.map_cons,List.sum_cons]
  rfl

theorem value_append (L H : List (Row A s)) :
    value A s (L ++ H) = value A s L + value A s H := by
  rw [value,List.map_append,List.sum_append]
  rfl

/-- View a birth column at a later grade, preserving its row labels. -/
def move (h : s ≤ t) (L : List (Row A s)) : List (Row A t) :=
  L.map fun j => ⟨j.val,j.property.trans h⟩

theorem move_length (h : s ≤ t) (L : List (Row A s)) :
    (move A h L).length = L.length := List.length_map _

theorem move_value (h : s ≤ t) (L : List (Row A s)) :
    value A t (move A h L) = structureMap X h (value A s L) := by
  induction L with
  | nil => rw [value_nil,map_zero]; rfl
  | cons j L ih =>
    change value A t (⟨j.val,j.property.trans h⟩ :: move A h L) = _
    rw [value_cons,ih,value_cons,map_add]
    exact congrArg (· + _) (A.columns.map_basis_of_mem h j.val j.property
      (j.property.trans h)).symm

theorem value_support (L : List (Row A s)) :
    (rows A s (value A s L)).ncard ≤ L.length := by
  let I := L.map Subtype.val
  refine (Set.ncard_le_ncard (t := (I.toFinset : Set A.Labels)) ?_).trans ?_
  · intro j hj
    by_contra h
    apply hj
    have hn : ∀ i ∈ L, j ≠ i.val := fun i hi he =>
      h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,he.symm⟩))
    clear hj h I
    induction L with
    | nil => rw [value_nil,map_zero]
    | cons i L ih =>
      rw [value_cons,map_add,off_row A s i j (hn i List.mem_cons_self),zero_add]
      exact ih fun a ha => hn a (List.mem_cons_of_mem i ha)
  rw [Set.ncard_coe_finset]
  exact I.toFinset_card_le.trans_eq (List.length_map _)

/-- A table of sparse columns and its interpretation as a morphism. -/
structure Table (B : Grading Y) (f : X ⟶ Y) (b : ℕ) where
  /-- One list for each stored column. -/
  col : ∀ i, List (Row B (A.birth i))
  correct : ∀ i, value B (A.birth i) (col i) = (f.app _).hom (initial A i)
  bound : ∀ i, (col i).length ≤ b

variable {A} {B : Grading Y} {f : X ⟶ Y} {b : ℕ} (D : Table A B f b)

namespace Table

/-- Lookup at an arbitrary grade. -/
def get (s : P) (j : Row A s) := move B j.property (D.col j.val)

theorem get_value (j : Row A s) :
    value B s (D.get s j) = (f.app s).hom (A.columns.basis s j) := by
  rw [get,move_value,D.correct,← app_structureMap,initial,
    A.columns.map_basis_of_mem j.property j.val le_rfl j.property]
  rfl

theorem get_length (j : Row A s) : (D.get s j).length ≤ b := by
  rw [get,move_length]
  exact D.bound _

include D in
theorem support (i : A.Labels) :
    (rows B (A.birth i) ((f.app _).hom (initial A i))).ncard ≤ b := by
  rw [← D.correct]
  exact (value_support _ _).trans (D.bound _)

include D in
theorem entries : nnz A B f ≤ Nat.card A.Labels * b :=
  per_column _ _ _ D.support

end Table

end TopComb.TowerScatter
