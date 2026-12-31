module

public import TopComb.TowerRuntime.Matrices

/-!
# PiRep with both sparse lifts read from arrays

The same emission orders and the same forest solvers are used in the
work bound and the homology comparison. The indexed table charge
includes the initialization for every scatter.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open TopComb.TowerAlgorithm TopComb.TowerOrder TopComb.TowerStorage
open scoped Classical

universe u v

namespace TopComb.TowerRuntime

variable {P : Type u} [PartialOrder P]

variable [Fintype P] (D : Hasse P) {α : Type v} {V : P → Type u}
    [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    (k : Type) [Field k] [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)

/-- Costs common to all three chain groups and the two Lift systems. -/
def preparation :=
  let U := streams D (right k T j)
  let M := streams D (middle k T j)
  let W := streams D (target k T j)
  setup D + emit D (right k T j) + emit D (middle k T j) + emit D (target k T j) +
    (addressWork T lab + faceWork k T lab j + storage (tables U M W (data k T lab j)))

theorem preparation_le :
    preparation D k T lab j ≤ 161 * (max 1 (encode T lab).size)^2 * size P := by
  let N := max 1 (encode T lab).size
  have hn : 1 ≤ N := le_max_left _ _
  have hm : (encode T lab).size ≤ N := le_max_right _ _
  have hu := prepare_le D _ hn ((right_le k T lab j).trans hm)
  have hc := emit_le D _ hn ((middle_le k T lab j).trans hm)
  have hw := emit_le D _ hn ((target_le k T lab j).trans hm)
  have he := Nat.add_le_add (Nat.add_le_add hu hc) hw
  have hs : 26*N*size P + 5*N*size P + 5*N*size P ≤ 36*N^2*size P := by
    rw [show 26*N*size P + 5*N*size P + 5*N*size P = 36*N*size P by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 (Nat.le_self_pow (by decide) _))
  exact (Nat.add_le_add (he.trans hs) (indexed_bound k T lab j _ _ _)).trans_eq
    (by unfold N; ring)

/-- Theorem 25(4), with the two scatter computations and an explicit
order from the supplied Hasse arcs. -/
theorem pirep :
    let L := (sort D).1
    let U := streams D (right k T j)
    let M := streams D (middle k T j)
    let W := streams D (target k T j)
    let H := tables U M W (data k T lab j)
    Events.Order Finset.univ L ∧ Realizes k T lab j U M W L ∧
    ∃ F : ∀ s, List (Pivot W.run s), (∀ s, Solves W.run s (F s)) ∧
      (∀ i, readout W.run _ (F (M.run.R.rel.birth i)) (Columns.result H.first H.outgoing i) =
        ((lifts (T.segment k j) U.run M.run W.run).r.app _).hom (initial M.run.R.rel i)) ∧
      (∀ i, readout W.run _ (F (U.run.R.graded.birth i))
        (Columns.result H.incoming H.outgoing i) =
        ((corrected (T.segment k j) U.run M.run W.run).θ.app _).hom (initial U.run.R.graded i)) ∧
      preparation D k T lab j + charge k T lab j U M W L F ≤
        307 * (max 1 (encode T lab).size)^2 * size P := by
  intro L U M W H
  have h := assembly k T lab j U M W (sort_order D)
  obtain ⟨F,hF,_,hc⟩ := h.systems
  exact ⟨sort_order D,h,F,hF,fun i => Columns.relation H i _ (hF _),
    fun i => Columns.correction H i _ (hF _),
    (Nat.add_le_add (preparation_le D k T lab j) hc).trans_eq (by ring)⟩

end TopComb.TowerRuntime
