module

public import TopComb.TowerAlgorithm.Reduction

/-!
# The combined PiRep calculation on a finite tower

The same traversals and solver orders are used for the correctness
and operation bounds. Each grade is visited after all its predecessors.
The order on incoming simplex records may be chosen independently at
each grade in each of the three degrees.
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

universe v

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Fintype P] (k) [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)

variable (U : Order (right k T j)) (M : Order (middle k T j)) (W : Order (target k T j))

/-- The explicit charges for the complete calculation without Reduce.
The work of recording separate tests is an upper bound even when an
incoming column repeats an earlier column. -/
def charge (L : List P) (F : ∀ s, List (Pivot W.run s)) :=
  (Events.sweep (encode T lab) L).2 + (U.slots + M.slots + W.slots) +
    (tables U M W (data k T lab j)).preparation +
    total (T.segment k j) U.run M.run W.run F

/-- A single collection of lists and matrices realizes the operation bounds,
the sparse Lift computation and the comparison with simplicial homology. -/
structure Realizes (L : List P) : Prop where
  decoded : ∀ x, ((Events.sweep (encode T lab) L).1 x : Set (Finset α)) = faces T lab x
  walked : Walked U.run ∧ Walked M.run ∧ Walked W.run
  tested : ∀ s, Tested U.run s ∧ Tested M.run s ∧ Tested W.run s
  minimal : Minimal M.run.minimal
  correct : IsPiRep (T.segment k j) (corrected (T.segment k j) U.run M.run W.run).segment
  systems : ∃ F : ∀ s, List (Pivot W.run s),
    (∀ s, Solves W.run s (F s)) ∧ Reads (tables U M W (data k T lab j)) F ∧
      charge k T lab j U M W L F ≤ 146 * (max 1 (encode T lab).size)^2 * size P

theorem assembly {L : List P} (h : Events.Order Finset.univ L) :
    Realizes k T lab j U M W L := by
  let N := max 1 (encode T lab).size
  have hn : (encode T lab).size ≤ N := le_max_right _ _
  have hu := (right_le k T lab j).trans hn
  have hm := (middle_le k T lab j).trans hn
  have hw := (target_le k T lab j).trans hn
  obtain ⟨F,hF,hc⟩ := total_bound (T.segment k j) U.run M.run W.run
    (le_max_left _ _) hu hm hw
  refine ⟨?_,⟨U.walked,M.walked,W.walked⟩,fun s => ⟨U.tests s,M.tests s,W.tests s⟩,
    M.minimal,piRep _ _ _ _,F,hF,reads _ hF,?_⟩
  · rw [Events.sweep_eq]
    exact (Events.evaluate T lab h).1
  have hp : (tables U M W (data k T lab j)).preparation ≤ 23 * N^2 * size P :=
    (prepare k T lab j U M W).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)) (Nat.le_add_right _ _))
  have h₂ : N ≤ N^2 := Nat.le_self_pow (by decide) _
  have hs := Nat.add_le_add
    (Nat.add_le_add (U.slots_le (hu.trans h₂)) (M.slots_le (hm.trans h₂)))
    (W.slots_le (hw.trans h₂))
  unfold charge
  rw [Events.sweep_eq]
  exact (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Events.all_dimensions T lab h) hs) hp) hc).trans_eq (by unfold N; ring)

/-- Existence for every degree, including zero, with no supplied orders. -/
theorem tower :
    ∃ (L : List P) (U : Order (right k T j)) (M : Order (middle k T j))
        (W : Order (target k T j)), Events.Order Finset.univ L ∧ Realizes k T lab j U M W L := by
  obtain ⟨L,hL⟩ := Events.order_exists P
  exact ⟨L,enumerate _,enumerate _,enumerate _,hL,assembly k T lab j _ _ _ hL⟩

end TopComb.TowerAlgorithm
