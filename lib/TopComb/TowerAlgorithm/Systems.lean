module

public import TopComb.TowerAlgorithm.Tests

/-!
# Preparing the systems for the selected presentation

The choices of representatives and of the generator columns do not
depend on the first relation order. Incidence lists and forest systems
use exactly the new order and the forest selected by traversal.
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

variable [Finite P] [CharP k 2] {S : Segment P k} {U : Presentation S.R}
    {M : Presentation S.C} {W : Presentation S.L} {a b : ℕ}
    (R : Order U) (C : Order M) (L : Order W)

/-- The sparse matrices corresponding to the three incoming streams. -/
def tables (H : Tables S U M W a b) : Tables S R.run C.run L.run a b :=
  ⟨H.incoming,H.outgoing,(edge_table C.run).some⟩

/-- Both Lift systems, for the same leaf orders and the same matrices. -/
def Reads (H : Tables S U M W a b) (D : ∀ s, List (Pivot W s)) : Prop :=
  (∀ i, readout W _ (D (M.R.rel.birth i)) (H.first.demand H.outgoing i) =
    ((lifts S U M W).r.app _).hom (initial M.R.rel i)) ∧
  ∀ i, readout W _ (D (U.R.graded.birth i)) (H.incoming.demand H.outgoing i) =
    ((corrected S U M W).θ.app _).hom (initial U.R.graded i)

omit [CharP k 2] in
theorem reads (H : Tables S U M W a b) {D : ∀ s, List (Pivot W s)}
    (hd : ∀ s, Solves W s (D s)) : Reads H D :=
  ⟨fun i => H.lift_relation i _ (hd _),fun i => H.lift_correction i _ (hd _)⟩

section Charge

universe v

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    (k) (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)
    (U' : Order (right k T j)) (M' : Order (middle k T j)) (W' : Order (target k T j))

theorem prepare :
    (tables U' M' W' (data k T lab j)).preparation ≤
      23 * (encode T lab).size^2 * Nat.card P := by
  let n := (encode T lab).size
  let w := width (encode T lab)
  have ha : w ≤ n := width_size T lab
  have hb : w^2 ≤ 2*n := width_square T lab
  have hc : 6 + 3*w + 8*w + 3*(w*w) ≤ 6 + 17*n := by nlinarith only [ha,hb]
  have he : n ≤ n^2 := Nat.le_self_pow (by decide) n
  refine ((tables U' M' W' (data k T lab j)).preparation_le
    (right_le k T lab j) (middle_le k T lab j)).trans
    ((Nat.mul_le_mul_left _ hc).trans ?_)
  change n * Nat.card P * (6 + 17*n) ≤ 23 * n^2 * Nat.card P
  nlinarith only [Nat.mul_le_mul_right (Nat.card P) he]

end Charge

end TopComb.TowerAlgorithm
