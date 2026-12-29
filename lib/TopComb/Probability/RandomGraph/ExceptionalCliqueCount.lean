module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

/-!
# Counting nonordinary clique attachments

A newly arrived vertex has a prescribed parent set of `d` older neighbors.
Any distinct `d`-set of older neighbors must use at least one extra neighbor.
A total budget of `J` extra neighbors therefore bounds the number of
nonordinary `(d+1)`-clique candidates by `J * choose (d+J) d`.
This counts candidates, so no assumption that the older-neighbor sets induce
cliques is needed.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace TopComb.RandomGraph

variable {α β : Type*} [DecidableEq β]

/-- Nonordinary candidate neighbor sets at a given arrival. -/
def exceptionalNeighborSets (d : ℕ) (P N : Finset β) : Finset (Finset β) :=
  (N.powersetCard d).erase P

/-- A bound for one arrival, weighted by the number of extra older neighbors. -/
theorem card_exceptionalNeighborSets_le {d J : ℕ} (P N : Finset β)
    (hPN : P ⊆ N) (hP : P.card = d) (hJ : (N \ P).card ≤ J) :
    (exceptionalNeighborSets d P N).card ≤ (N \ P).card * (d + J).choose d := by
  by_cases hz : (N \ P).card = 0
  · have he : P = N := eq_of_subset_of_card_le hPN (by
      have h := card_sdiff_add_card_eq_card hPN
      omega)
    subst N
    rw [exceptionalNeighborSets, ← hP, powersetCard_self]
    simp
  · have hsz : N.card ≤ d + J := by
      have h := card_sdiff_add_card_eq_card hPN
      omega
    calc
      _ ≤ (N.powersetCard d).card := card_erase_le
      _ = N.card.choose d := card_powersetCard _ _
      _ ≤ (d + J).choose d := Nat.choose_le_choose _ hsz
      _ = 1 * (d + J).choose d := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Pairs of a latest vertex and a nonordinary candidate of older neighbors. -/
def exceptionalFacetRepresentatives (s : Finset α) (d : ℕ)
    (P N : α → Finset β) : Finset (Σ _ : α, Finset β) :=
  s.sigma fun v => exceptionalNeighborSets d (P v) (N v)

/-- The total number of exceptional clique candidates is bounded by the total
extra-edge budget times a constant depending only on that budget and `d`. -/
theorem card_exceptionalFacetRepresentatives_le
    (s : Finset α) {d J : ℕ} (P N : α → Finset β)
    (hPN : ∀ v ∈ s, P v ⊆ N v) (hP : ∀ v ∈ s, (P v).card = d)
    (hJ : ∑ v ∈ s, (N v \ P v).card ≤ J) :
    (exceptionalFacetRepresentatives s d P N).card ≤ J * (d + J).choose d := by
  rw [exceptionalFacetRepresentatives, card_sigma]
  calc
    _ ≤ ∑ v ∈ s, (N v \ P v).card * (d + J).choose d := by
      refine sum_le_sum fun v hv => card_exceptionalNeighborSets_le (P v) (N v)
        (hPN v hv) (hP v hv) ?_
      exact (single_le_sum (f := fun w => (N w \ P w).card) (fun _ _ => Nat.zero_le _) hv).trans hJ
    _ = (∑ v ∈ s, (N v \ P v).card) * (d + J).choose d := by rw [sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hJ

end TopComb.RandomGraph
