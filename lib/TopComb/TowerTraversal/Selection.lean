module

public import TopComb.TowerTraversal.Endpoints

/-!
# Choosing every active forest by graph search

The spanning forest of each active graph can be computed solely
from the current relation records and the predecessor outputs.
The associated presentation retains its minimality data.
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

variable [Finite P]

/-- The two lists at a grade. -/
def incomingList (s : P) := old A s (fun t _ => A.F.tree t)

/-- Edge list after Collapse and Generator have supplied new relations. -/
def activeList (s : P) := full A s (fun t _ => A.F.tree t)

/-- Traversal of the entire active graph. -/
def activeSearch (s : P) := traverse A s (activeList A s)

/-- Traversal of the inherited graph for labeling components. -/
def inheritedSearch (s : P) := traverse A s (incomingList A s)

/-- The chosen forest at each grade agrees with the traversal output. -/
def Walked := ∀ s, A.F.tree s = (activeSearch A s).kept

/-- Recursion up the Hasse diagram, using precisely the selected labels. -/
def chosen : P → Set A.R.rel.Labels :=
  wellFounded_lt.fix (fun s H => (traverse A s (full A s H)).kept)

theorem chosen_eq (s : P) :
    chosen A s = (traverse A s (full A s (fun t _ => chosen A t))).kept :=
  WellFounded.fix_eq wellFounded_lt
    (fun s H => (traverse A s (full A s H)).kept) s

/-- The output meets the forest invariant used for RelRel and Lift. -/
def forest : Forest A.R.rel A.R.p := by
  have h (s) : Result (A.R.graded.columns.basis s) (column A.R.rel A.R.p s)
      (ForestResolution.active A.R.rel s (fun t _ => chosen A t))
      (traverse A s (full A s (fun t _ => chosen A t))) := by
    rw [← mem_full A]
    exact traverse_spec _ _ _
  refine ⟨chosen A,fun s => ?_,fun s => ?_,fun s => ?_⟩
  · rw [chosen_eq A s]
    exact (h s).sub
  · rw [chosen_eq A s]
    exact (h s).indep
  · rw [chosen_eq A s]
    exact (h s).spans

/-- Use traversal for the forests, leaving the graded presentation fixed. -/
def rebuild : Presentation X := {A with F := forest A}

theorem walked_rebuild : Walked (rebuild A) := fun s => chosen_eq A s

theorem rebuilt_columns :
    Nat.card (rebuild A).raw.rel.Labels ≤ generators A.basis * Nat.card P ∧
    Nat.card (rebuild A).raw.syz.Labels ≤ generators A.basis * TowerSize.edges P :=
  (rebuild A).bounds

theorem rebuilt_minimal : Minimal (rebuild A).minimal := (rebuild A).minimal_spec

end TopComb.TowerTraversal
