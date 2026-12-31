module

public import TopComb.TowerStorage.Events
public import TopComb.TowerStorage.Aggregate

/-!
# Indexed access costs for the tower algorithm

The two boundary scans each need at most one parent sort and one address
per deleted face of a generator. Simultaneous charges for the three tables,
initialization and accumulation use the orders chosen by traversal.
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

open TowerTraversal TowerAlgorithm

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Fintype P] (k) [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)
    (U' : Order (right k T j)) (M' : Order (middle k T j)) (W' : Order (target k T j))

/-- One call to the deleted-face procedure per boundary column, allowing
its full budget even on the zero boundary. -/
def faceWork :=
  let b := width (encode T lab)
  (Nat.card (right k T j).R.graded.Labels + Nat.card (middle k T j).R.graded.Labels) *
    (8*b^2 + 5*b)

theorem face_bound :
    faceWork k T lab j ≤ 42 * (encode T lab).size^2 * Nat.card P := by
  let n := (encode T lab).size
  let b := width (encode T lab)
  have hx : 8*b^2 + 5*b ≤ 21*n := by
    have hw : b ≤ n := width_size T lab
    have hb : b^2 ≤ 2*n := width_square T lab
    omega
  have hr := right_le k T lab j
  have hm := middle_le k T lab j
  rw [generators_eq (right k T j).graphic] at hr
  rw [generators_eq (middle k T j).graphic] at hm
  exact (Nat.mul_le_mul (Nat.add_le_add (with_nodes _ hr) (with_nodes _ hm))
    hx).trans_eq (by unfold n; ring)

theorem indexed_bound :
    addressWork T lab + faceWork k T lab j +
      storage (tables U' M' W' (data k T lab j)) ≤
    125 * (max 1 (encode T lab).size)^2 * size P := by
  let n := (encode T lab).size
  have hp : Nat.card P ≤ size P := Nat.le_add_right _ _
  have h (a : ℕ) : a * n^2 * Nat.card P ≤ a * (max 1 n)^2 * size P :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)) hp
  exact (Nat.add_le_add (Nat.add_le_add (address_bound T lab)
    ((face_bound k T lab j).trans (h 42)))
    ((tower_storage k T lab j U' M' W').trans (h 53))).trans_eq (by unfold n; ring)

end TopComb.TowerStorage
