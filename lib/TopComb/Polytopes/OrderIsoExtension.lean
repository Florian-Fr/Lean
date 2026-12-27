module

public import Mathlib.Order.Hom.WithTopBot

/-!
# Order isomorphisms of proper parts

An order isomorphism between the parts of two ordered sets that lie below the greatest elements
extends to the ordered sets, and the same holds for the parts above the least elements. These facts
are used for face lattices of products and free sums, where only the proper faces have a simple
description.

* `TopComb.Polytopes.orderIsoOfNeTop`, `TopComb.Polytopes.neTopOrderIso`: extension and restriction
  for the elements `x ≠ ⊤`.
* `TopComb.Polytopes.orderIsoOfNeBot`, `TopComb.Polytopes.neBotOrderIso`: the same for `x ≠ ⊥`.
* `TopComb.Polytopes.neBotDualOrderIso`: the elements `x ≠ ⊥` of an ordered set in the opposite
  order.
-/

@[expose] public section

namespace TopComb.Polytopes

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y]

open scoped Classical in
/-- An isomorphism of the parts below the greatest elements extends to the ordered sets. -/
noncomputable def orderIsoOfNeTop [OrderTop X] [OrderTop Y]
    (e : {x : X // x ≠ ⊤} ≃o {y : Y // y ≠ ⊤}) : X ≃o Y :=
  WithTop.subtypeOrderIso.symm.trans (e.withTopCongr.trans WithTop.subtypeOrderIso)

open scoped Classical in
/-- An isomorphism of the parts above the least elements extends to the ordered sets. -/
noncomputable def orderIsoOfNeBot [OrderBot X] [OrderBot Y]
    (e : {x : X // x ≠ ⊥} ≃o {y : Y // y ≠ ⊥}) : X ≃o Y :=
  WithBot.subtypeOrderIso.symm.trans (e.withBotCongr.trans WithBot.subtypeOrderIso)

/-- The restriction of an order isomorphism to the parts below the greatest elements. -/
def neTopOrderIso [OrderTop X] [OrderTop Y] (e : X ≃o Y) :
    {x : X // x ≠ ⊤} ≃o {y : Y // y ≠ ⊤} where
  toEquiv := e.toEquiv.subtypeEquiv fun _ => not_congr (map_eq_top_iff e).symm
  map_rel_iff' := e.le_iff_le

/-- The restriction of an order isomorphism to the parts above the least elements. -/
def neBotOrderIso [OrderBot X] [OrderBot Y] (e : X ≃o Y) :
    {x : X // x ≠ ⊥} ≃o {y : Y // y ≠ ⊥} where
  toEquiv := e.toEquiv.subtypeEquiv fun _ => not_congr (map_eq_bot_iff e).symm
  map_rel_iff' := e.le_iff_le

/-- The part above the least element, in the opposite order, is the part of the opposite ordered set
below its greatest element. -/
def neBotDualOrderIso [OrderBot X] : {x : X // x ≠ ⊥}ᵒᵈ ≃o {x : Xᵒᵈ // x ≠ ⊤} where
  toFun x := ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
  invFun x := OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The opposite order of a product is the product of the opposite orders. -/
def prodDualOrderIso (X Y : Type*) [Preorder X] [Preorder Y] : (X × Y)ᵒᵈ ≃o Xᵒᵈ × Yᵒᵈ where
  toFun x := (OrderDual.toDual (OrderDual.ofDual x).1, OrderDual.toDual (OrderDual.ofDual x).2)
  invFun x := OrderDual.toDual (OrderDual.ofDual x.1, OrderDual.ofDual x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end TopComb.Polytopes
