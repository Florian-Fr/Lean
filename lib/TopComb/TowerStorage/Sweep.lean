module

public import TopComb.TowerStorage.Word

/-!
# An indexed execution of the complete decoding pass

The table at each edge is computed only from its collapse events.
Its source list is taken from the state already computed on previous
grades. Induction on the processing order identifies the entire pass
with the abstract sweep.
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

namespace Dictionary

open Finset

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Fintype P] (T : Tower V) (lab : ∀ x, V x ↪ α)

/-- Apply the edge tables to the lists already stored at predecessor grades. -/
def step (M : Events.Active P α) (y : P) :=
  let D := encode T lab
  D.atGrade y ∪ (Events.parents y).biUnion fun x =>
    let R := table x y T lab (Vector.replicate _ 0)
    Events.keys ((M x).toList.map fun σ =>
      Events.replace (fun a => (R.get (index T lab a)).getD a) σ.toList)

/-- A reverse topological pass, with the tail evaluated first. -/
def decode : List P → Events.Active P α
  | [] => fun _ => ∅
  | y :: L =>
    let M := decode L
    Function.update M y (step T lab M y)

theorem step_eq (M : Events.Active P α) (y : P)
    (hm : ∀ x, x ⋖ y → M x = (encode T lab).atNode x) :
    step T lab M y = (Events.collect (encode T lab) M y).1 := by
  unfold step Events.collect
  dsimp only
  congr 1
  refine Finset.biUnion_congr rfl fun x hx => ?_
  have he : x ⋖ y := by simpa [Events.parents] using hx
  rw [hm x he]
  exact congrArg Events.keys (execute_eq T lab x y he)

theorem decode_eq {s : Finset P} {L : List P} (h : Events.Order s L) :
    decode T lab L = (Events.sweep (encode T lab) L).1 := by
  induction h with
  | nil => rfl
  | @step s L y h hy prev ih =>
    have hp (x : P) (hx : x ⋖ y) :
        (Events.sweep (encode T lab) L).1 x = (encode T lab).atNode x := by
      rw [Events.sweep_eq]
      exact (Events.run_spec T lab h).1 _ (prev x hx)
    rw [decode,ih,step_eq T lab _ y hp,Events.sweep]

theorem decode_exact {L : List P} (h : Events.Order Finset.univ L) (x : P) :
    (decode T lab L x : Set (Finset α)) = faces T lab x := by
  rw [decode_eq T lab h,Events.sweep_eq]
  exact (Events.evaluate T lab h).1 x

end Dictionary

end TopComb.TowerStorage
