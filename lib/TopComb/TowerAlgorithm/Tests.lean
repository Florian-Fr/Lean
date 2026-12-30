module

public import TopComb.TowerAlgorithm.Stream

/-!
# Counting the candidate tests without removing repetitions

The component labels computed by traversal give exactly the
greedy output even when several records have the same column.
Counting a full test at every record also covers zero columns.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

variable [Finite P] (A : Presentation X) (s : P)

/-- Endpoints supplied to the component test have the correct column
and the destination is a representative or the deleted row. -/
def Endpoints (a b : (ker A.R.α).obj s → Node A s) :=
  ∀ x ∈ A.order s, ToRep (A.R.graded.columns.basis s) (LinearMap.ker (A.R.α.app s).hom)
    (proj A s) x (a x) (b x)

/-- The accepted columns of the uncompressed list. -/
def Tested := ∃ a b, Endpoints A s a b ∧
    (pass ((inheritedSearch A s).label ∘ a) ((inheritedSearch A s).label ∘ b)
      (A.order s)).1 = TowerBases.born A.R s

theorem tested : Tested A s := by
  have h (x : (ker A.R.α).obj s) :
      ∃ a b, x ∈ A.order s → ToRep (A.R.graded.columns.basis s)
        (LinearMap.ker (A.R.α.app s).hom) (proj A s) x a b := by
    by_cases hx : x ∈ A.order s
    · obtain ⟨a,b,he⟩ := toRep A s x (by rw [← A.candidates]; exact hx)
      exact ⟨a,b,fun _ => he⟩
    exact ⟨none,none,fun g => (hx g).elim⟩
  choose a b hab using h
  have heq (x y) := (same_label A s x y).trans (label_eq A s x y).symm
  refine ⟨a,b,hab,?_⟩
  rw [A.scanned,← pass_eq A s a b _ hab]
  exact pass_congr _ _ _ _ (fun x => heq (a x) (b x)) (fun x y => heq (a x) (a y)) _

namespace Order

variable {A} (O : Order A)

theorem tests : Tested O.run s := tested _ _

theorem checks : (O.run.order s).length ≤ (O.records s).length := by
  rw [O.length]
  exact O.count _

/-- Candidate slots charged in addition to the charges for distinct tests. -/
def slots [Fintype P] (O : Order A) := ∑ s, (O.records s).length

theorem slots_bound [Fintype P] : O.slots ≤ generators A.basis * TowerSize.edges P := by
  have h (s) := (O.length s).trans_le (entry_bound A s)
  refine (Finset.sum_le_sum fun s _ => h s).trans_eq ?_
  rw [← Finset.sum_mul, TowerSize.sum_incoming,mul_comm]

theorem slots_le [Fintype P] {n : ℕ} (h : generators A.basis ≤ n) :
    O.slots ≤ n * size P :=
  O.slots_bound.trans (Nat.mul_le_mul h (Nat.le_add_left _ _))

end Order

end TopComb.TowerAlgorithm
