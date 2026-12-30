module

public import TopComb.TowerTraversal.Cost

/-!
# Costs over a finite Hasse diagram

The component search and active spanning forest together with visits
and writing the presentation have linear cost in the product of the
compact size and Hasse size. The same graph searches also fit in the
quadratic bound for the full construction.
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

variable [Fintype P] {n : ℕ}

theorem searches_le (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    ∑ s, traversals A s ≤ 23 * n * size P := by
  refine (Finset.sum_le_sum fun s _ => traversals_bound A s hn hg).trans ?_
  rw [← Finset.mul_sum,sum_headers]

/-- The presentation charges include both traversals, grade and edge
headers, generator slots, candidate tests and sparse output. -/
def firstCost :=
  ∑ s, traversals A s + ∑ s, visits A s + nnz A.R.rel A.R.graded A.R.p

theorem first_bound (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    firstCost A ≤ 29 * n * size P := by
  have he := A.bounds.1.trans (Nat.mul_le_mul hg (Nat.le_add_right _ (TowerSize.edges P)))
  have hw := (first_entries A).trans (Nat.mul_le_mul_right 2 he)
  refine (Nat.add_le_add (Nat.add_le_add (searches_le A hn hg) (scans A hn hg)) hw).trans_eq ?_
  unfold size
  ring

variable (S : Segment P k) (U : Presentation S.R) (M : Presentation S.C) (W : Presentation S.L)

/-- The charges for all three degrees, including storage for equation (16). -/
def total (L : ∀ s, List (Pivot W s)) :=
  ∑ s, traversals U s + ∑ s, traversals M s + ∑ s, traversals W s +
    work U M W L + writes S U M W

theorem total_bound (hn : 1 ≤ n)
    (hu : generators U.basis ≤ n) (hm : generators M.basis ≤ n)
    (hw : generators W.basis ≤ n) :
    ∃ L : ∀ s, List (Pivot W s), (∀ s, Solves W s (L s)) ∧
      total S U M W L ≤ 109 * n^2 * size P := by
  obtain ⟨L,hL,hc⟩ := work_le U M W hn hu hm hw
  have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have h₁ := hn.trans h₂
  have su := searches_le U h₁ (hu.trans h₂)
  have sm := searches_le M h₁ (hm.trans h₂)
  have sw := searches_le W h₁ (hw.trans h₂)
  exact ⟨L,hL,(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add su sm) sw)
    hc) (writes_le S U M W hu hm hw)).trans_eq (by ring)⟩

end TopComb.TowerTraversal
