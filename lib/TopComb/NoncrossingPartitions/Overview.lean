module

public import TopComb.NoncrossingPartitions.AbsoluteOrder
public import TopComb.NoncrossingPartitions.Shellability

/-!
# The lattice of noncrossing partitions

The lattice `NC(n)` of the noncrossing partitions of `n` elements was introduced by G. Kreweras.
This file collects the results on it. In `TauCeti` it is
`TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))`, more generally
`TauCeti.NoncrossingPartition s` for a finite subset `s` of a linear order.

From `TauCeti`:

* it is a lattice (`TauCeti.NoncrossingPartition.instLattice`) with `catalan n` elements
  (`TauCeti.NoncrossingPartition.card_fin_eq_catalan`);
* it is isomorphic to its dual by the Kreweras complement
  (`TauCeti.NoncrossingPartition.krewerasOrderIso`);
* its Möbius number is `(-1) ^ (n - 1) * catalan (n - 1)`
  (`TauCeti.NoncrossingPartition.mu_bot_top_fin`).

From this folder:

* it is graded: `TopComb.NoncrossingPartition.covBy_iff`, `TopComb.NoncrossingPartition.gradeOrder`;
* it is EL-shellable: `TopComb.NoncrossingPartition.isELLabeling_mergeLabel`;
* the order complex of its proper part is shellable of dimension `n - 3` and homotopy equivalent to
  a wedge of `catalan (n - 1)` spheres: `TopComb.NoncrossingPartition.isShellable_orderComplex`,
  `TopComb.NoncrossingPartition.nonempty_homotopyEquiv_sphereWedge`;
* it is isomorphic to the interval `[1, c]` of the absolute order of the symmetric group for the
  cycle `c = (0 1 … n-1)`: `TopComb.AbsoluteOrder.noncrossingPartitionOrderIso`.

## Example

For `n = 4` there are `14` noncrossing partitions; the only partition with a crossing is
`{0, 2}, {1, 3}`. The proper part has `12` elements, `6` of rank one and `6` of rank two. Its order
complex is a connected graph with `12` vertices and `16` edges, and it is homotopy equivalent to a
wedge of `5` circles. The interval `[1, (0 1 2 3)]` of the absolute order of the symmetric group has
`14` elements.
-/

@[expose] public section

open Finset
open scoped ContinuousMap

namespace TopComb.NoncrossingPartition

/-- There are `14` noncrossing partitions of four elements. -/
example : Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) = 14 := by
  rw [TauCeti.NoncrossingPartition.card_fin_eq_catalan, catalan_eq_centralBinom_div]
  rfl

/-- The proper part of `NC(4)` is homotopy equivalent to a wedge of five circles. -/
example : Nonempty (Nerve.Poly (TauCeti.AbstractSimplicialComplex.orderComplex
    {P : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) //
      P ≠ ⊥ ∧ P ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
        TopCat.sphereWedge.{0} fun _ : ULift.{0} (Fin 5) => 1) := by
  have h : catalan 3 = 5 := by
    rw [catalan_eq_centralBinom_div]
    rfl
  have h' := nonempty_homotopyEquiv_sphereWedge (s := (univ : Finset (Fin 4))) (by simp)
  rwa [card_univ, Fintype.card_fin, h] at h'

/-- The interval below the cycle `(0 1 2 3)` in the absolute order has `14` elements. -/
example : Nat.card (Set.Iic (AbsoluteOrder.of (finRotate 4))) = 14 := by
  rw [← Nat.card_congr (AbsoluteOrder.noncrossingPartitionOrderIso 4).toEquiv,
    Nat.card_eq_fintype_card, TauCeti.NoncrossingPartition.card_fin_eq_catalan,
    catalan_eq_centralBinom_div]
  rfl

end TopComb.NoncrossingPartition
