module

public import TopComb.PosetSorting.LinearExtensions

/-!
# Linear extensions after deleting elements

Use the induced relation on the complement of a finite set of points.
-/

@[expose] public section

open Finset

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The relation induced on the complement of `A`. -/
abbrev deleteSet (r : X → X → Prop) (A : Finset X) : {z // z ∉ A} → {z // z ∉ A} → Prop :=
  fun a b => r a b

instance (r : X → X → Prop) [IsPartialOrder X r] (A : Finset X) :
    IsPartialOrder _ (deleteSet r A) :=
  Subtype.val_injective.isPartialOrder_onFun r

/-- The number of linear extensions of the induced subposet obtained by deleting `A`. -/
noncomputable def deletedCount (r : X → X → Prop) (A : Finset X) : ℕ :=
  #(linearExtensions (deleteSet r A))

theorem deletedCount_pos (r : X → X → Prop) [IsPartialOrder X r] (A : Finset X) :
    0 < deletedCount r A :=
  card_linearExtensions_pos (deleteSet r A)

@[simp] theorem deletedCount_empty (r : X → X → Prop) :
    deletedCount r ∅ = #(linearExtensions r) := by
  let e : {z : X // z ∉ (∅ : Finset X)} ≃ X :=
    ⟨Subtype.val, fun z => ⟨z, notMem_empty _⟩, fun _ => rfl, fun _ => rfl⟩
  exact card_linearExtensions_congr e (fun _ _ => Iff.rfl)

end TopComb.PosetSorting
