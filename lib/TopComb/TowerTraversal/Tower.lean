module

public import TopComb.TowerTraversal.Bounds

/-!
# Search bounds for encoded towers

The resulting presentations use the forest searches at every grade.
Both costs use the size of the original generator and edge-event lists.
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

open TopComb.TowerEvents

universe v

variable [Fintype P] (k) [CharP k 2]
variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)]
    [∀ x, Finite (V x)] (T : Tower V) (lab : ∀ x, V x ↪ α)

theorem presentation_cost (d : ℕ) :
    let A := rebuild (degree k T d)
    Walked A ∧ Minimal A.minimal ∧
      firstCost A ≤ 29 * max 1 (encode T lab).size * size P := by
  intro A
  exact ⟨walked_rebuild _,A.minimal_spec,first_bound A (le_max_left _ _)
    ((degree_le k T lab d).trans (le_max_right _ _))⟩

theorem tower_cost (d : ℕ) :
    let U := rebuild (right k T d)
    let M := rebuild (middle k T d)
    let W := rebuild (target k T d)
    let S := T.segment k d
    let n := max 1 (encode T lab).size
    Walked U ∧ Walked M ∧ Walked W ∧ IsPiRep S (corrected S U M W).segment ∧
      ∃ L : ∀ s, List (Pivot W s), (∀ s, Solves W s (L s)) ∧
        total S U M W L ≤ 109 * n^2 * size P := by
  intro U M W S n
  have hn : (encode T lab).size ≤ n := le_max_right _ _
  exact ⟨walked_rebuild _,walked_rebuild _,walked_rebuild _,piRep S U M W,
    total_bound S U M W (le_max_left _ _) ((right_le k T lab d).trans hn)
      ((middle_le k T lab d).trans hn) ((target_le k T lab d).trans hn)⟩

end TopComb.TowerTraversal
