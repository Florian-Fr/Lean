module

public import TopComb.TowerTraversal.Records

/-!
# The two endpoints of a graded relation

An edge uses the row labels of its birth column, carried to the
current grade. The graveyard row has value zero. A missing column
is represented by a loop, also of value zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

open TopComb.TowerWork

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}
variable (A : Presentation X)

/-- Vertex identifiers, including the deleted row. -/
abbrev Node (s : P) := Option (Available A.R.toGenerators s)

/-- A record of both endpoint labels at birth. -/
def Describes (e : A.R.rel.Labels)
    (z : Node A (A.R.rel.birth e) × Node A (A.R.rel.birth e)) : Prop :=
  let D := A.R.graded.columns.basis (A.R.rel.birth e)
  column A.R.rel A.R.p _ e = vertex D z.1 - vertex D z.2

theorem has_endpoints (e : A.R.rel.Labels) : ∃ z, Describes A e z := by
  have h := A.graphic.2.2 e
  have he : Edge (A.R.graded.columns.basis (A.R.rel.birth e))
      (column A.R.rel A.R.p (A.R.rel.birth e) e) := by
    rw [column,unit_eq A.R.rel le_rfl]
    exact h
  rcases he with ⟨i,hi⟩ | ⟨i,j,_,he⟩
  · exact ⟨(some i,none),hi.trans (sub_zero _).symm⟩
  exact ⟨(some i,some j),he⟩

/-- One orientation for each stored edge. -/
def ends (e : A.R.rel.Labels) := (has_endpoints A e).choose

/-- Carry a vertex across grades by preserving its row label. -/
def carry {s t : P} (h : t ≤ s) (x : Node A t) : Node A s :=
  x.map fun i => ⟨i.val,i.property.trans h⟩

theorem carry_vertex {s t : P} (h : t ≤ s) (x : Node A t) :
    vertex (A.R.graded.columns.basis s) (carry A h x) =
      structureMap A.R.G h (vertex (A.R.graded.columns.basis t) x) := by
  cases x with
  | none => exact (map_zero _).symm
  | some i => exact (A.R.graded.columns.map_basis_of_mem h i.val i.property
      (i.property.trans h)).symm

variable (s : P)

/-- The endpoints at the current grade use the same stored row indices. -/
def pairAt (e : A.R.rel.Labels) : Node A s × Node A s :=
  if h : A.R.rel.birth e ≤ s then
    (carry A h (ends A e).1,carry A h (ends A e).2)
  else (none,none)

theorem pairAt_spec (e : A.R.rel.Labels) :
    column A.R.rel A.R.p s e =
      vertex (A.R.graded.columns.basis s) (pairAt A s e).1 -
      vertex (A.R.graded.columns.basis s) (pairAt A s e).2 := by
  unfold pairAt
  split
  · rename_i h
    have he : Describes A e (ends A e) := (has_endpoints A e).choose_spec
    unfold Describes at he
    simp only [carry_vertex,← map_sub,← he]
    exact (move_column A.R.rel A.R.p h le_rfl).symm
  · rename_i h
    simp [column,ForestResolution.unit,h,vertex]

/-- Run the labeled traversal on a list of relation labels. -/
def traverse (l : List A.R.rel.Labels) : State (Node A s) A.R.rel.Labels :=
  have := A.R.graded.finite
  let _ := Fintype.ofFinite (Node A s)
  search (fun e => (pairAt A s e).1) (fun e => (pairAt A s e).2) l none

theorem traverse_spec (l : List A.R.rel.Labels) :
    Result (A.R.graded.columns.basis s) (column A.R.rel A.R.p s)
      {e | e ∈ l} (traverse A s l) := by
  have := A.R.graded.finite
  let _ := Fintype.ofFinite (Node A s)
  let _ : Fintype (Option {a // s ∈ Set.Ici (A.R.graded.birth a)}) := Fintype.ofFinite _
  have h : Encodes (A.R.graded.columns.basis s) (column A.R.rel A.R.p s)
      (fun e => (pairAt A s e).1) (fun e => (pairAt A s e).2) l :=
    fun e _ => pairAt_spec A s e
  exact h.result

end TopComb.TowerTraversal
