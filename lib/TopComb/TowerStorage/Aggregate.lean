module

public import TopComb.TowerStorage.Lift
public import TopComb.TowerAlgorithm.Systems

/-!
# Storage bounds for the three matrices and both families of demands

All counts include array initialization. The sparse matrix charge includes
all column pointers and list cells. The demand charge includes clearing a
fresh buffer even when several successive systems have the same grade.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerEvents
open scoped Classical

universe u v w

namespace TopComb.TowerStorage

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

open Columns TowerAlgorithm

variable [Finite P] {S : Segment P k} {U : Presentation S.R}
    {M : Presentation S.C} {W : Presentation S.L} {a b : ℕ} (H : Tables S U M W a b)

/-- Number of words to materialize the three matrices and operations on
the buffers used in the two families of systems. -/
def storage :=
  words (store H.first) + words (store H.incoming) + words (store H.outgoing) +
    ticks k (store H.first) (store H.outgoing) +
    ticks k (store H.incoming) (store H.outgoing)

theorem storage_le {n : ℕ} (hu : generators U.basis ≤ n)
    (hm : generators M.basis ≤ n) (hw : generators W.basis ≤ n) :
    storage H ≤ 7 * n^2 * Nat.card P + 2 * H.preparation := by
  have hr : Nat.card M.R.rel.Labels ≤ n * Nat.card P :=
    M.bounds.1.trans (Nat.mul_le_mul_right _ hm)
  rw [generators_eq U.graphic] at hu
  rw [generators_eq W.graphic] at hw
  have hw₁ := Nat.mul_le_mul hr hw
  have hw₂ := Nat.mul_le_mul (with_nodes _ hu) hw
  have hg := H.first.formation_bound.trans (Nat.mul_le_mul_right _ hr)
  have hp := Nat.mul_le_mul_right (Nat.card P) (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  unfold storage Tables.preparation
  erw [words_eq,words_eq,words_eq,ticks_eq,ticks_eq]
  have hn : H.first.formation + Nat.card M.R.rel.Labels * Nat.card W.R.graded.Labels +
      Nat.card U.R.graded.Labels * Nat.card W.R.graded.Labels ≤ 7 * n^2 * Nat.card P := by
    nlinarith only [hg,hw₁,hw₂,hp]
  omega

open TowerTraversal

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    (k) [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)
    (U' : Order (right k T j)) (M' : Order (middle k T j)) (W' : Order (target k T j))

theorem tower_storage :
    storage (tables U' M' W' (data k T lab j)) ≤
      53 * (encode T lab).size^2 * Nat.card P := by
  refine (storage_le (tables U' M' W' (data k T lab j))
    (right_le k T lab j) (middle_le k T lab j) (target_le k T lab j)).trans ?_
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (prepare k T lab j U' M' W')) _).trans_eq (by ring)

end TopComb.TowerStorage
