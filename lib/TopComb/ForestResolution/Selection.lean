module

public import TopComb.TowerSize.Bounds

/-!
# The active graph and the selected forest

In the PiRep construction of arXiv:2505.08755 the active edges are
the union of predecessor forests together with the new relations.
A spanning forest is specified algebraically by a maximal independent
subset of the incidence columns, retaining the edge labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}
open TopComb.TowerBases

/-- A column label denotes zero before it is born. -/
def unit (B : Grading Y) (s : P) (i : B.Labels) : Y.obj s :=
  if h : B.birth i ≤ s then B.columns.basis s ⟨i,h⟩ else 0

theorem unit_eq (B : Grading Y) {s : P} {i : B.Labels} (h : B.birth i ≤ s) :
    unit B s i = B.columns.basis s ⟨i,h⟩ := dite_eq_left h

theorem move_unit (B : Grading Y) {s t : P} {i : B.Labels} (h : t ≤ s)
    (hi : B.birth i ≤ t) : structureMap Y h (unit B t i) = unit B s i := by
  rw [unit_eq B hi, unit_eq B (hi.trans h), B.columns.map_basis_of_mem h i hi (hi.trans h)]

/-- The incidence column indexed by `i` at grade `s`. -/
def column (B : Grading Y) (p : Y ⟶ X) (s : P) (i : B.Labels) :=
  (p.app s).hom (unit B s i)

theorem move_column (B : Grading Y) (p : Y ⟶ X) {s t : P} {i : B.Labels} (h : t ≤ s)
    (hi : B.birth i ≤ t) : structureMap X h (column B p t i) = column B p s i := by
  rw [column, column, ← app_structureMap, move_unit B h hi]

/-- Union of the predecessor forests and the relations born at this grade. -/
def active (B : Grading Y) (s : P) (H : ∀ t : P, t < s → Set B.Labels) : Set B.Labels :=
  {i | B.birth i = s ∨ ∃ t : P, ∃ h : t ⋖ s, i ∈ H t h.lt}

/-- A choice of spanning forests along the Hasse diagram. -/
structure Forest (B : Grading Y) (p : Y ⟶ X) where
  /-- Relations retained at each grade. -/
  tree : P → Set B.Labels
  sub : ∀ s, tree s ⊆ active B s (fun t _ => tree t)
  indep : ∀ s, LinearIndepOn k (column B p s) (tree s)
  spans : ∀ s, column B p s '' active B s (fun t _ => tree t) ⊆
    Submodule.span k (column B p s '' tree s)

variable (B : Grading Y) (p : Y ⟶ X)

/-- Choose a basis of columns from the active edges. -/
theorem choose_edges (s : P) (S : Set B.Labels) :
    ∃ T ⊆ S, LinearIndepOn k (column B p s) T ∧
      column B p s '' S ⊆ Submodule.span k (column B p s '' T) := by
  have hi : LinearIndepOn k (column B p s) ∅ := by simp
  obtain ⟨T,hT,-,hs,ht⟩ := exists_linearIndepOn_extension hi (Set.empty_subset S)
  exact ⟨T,hT,ht,hs⟩

/-- Selection at every grade by well-founded recursion. -/
def select [Finite P] : Forest B p := by
  let step := fun s H => (choose_edges B p s (active B s H)).choose
  let T : P → Set B.Labels := wellFounded_lt.fix step
  have he (s) : T s = (choose_edges B p s (active B s (fun t _ => T t))).choose :=
    WellFounded.fix_eq wellFounded_lt step s
  refine ⟨T,fun s => ?_,fun s => ?_,fun s => ?_⟩
  · rw [he s]
    exact (choose_edges B p s _).choose_spec.1
  · rw [he s]
    exact (choose_edges B p s _).choose_spec.2.1
  · rw [he s]
    exact (choose_edges B p s _).choose_spec.2.2

end TopComb.ForestResolution
