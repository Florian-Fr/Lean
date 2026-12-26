module

public import TopComb.InducedSubcomplexes.BalancedExample

/-!
# Induced subcomplexes, overview

Let `K` be a simplicial complex and `A` a set of vertices. If the links of all faces without
vertices in `A` are highly connected, then `K` and the subcomplex that is induced on `A` have the
same connectivity up to that degree. The complexes and posets may be infinite; only the faces
outside of `A` need a bounded number of vertices. In this directory `IsConnBelow n X` says that `X`
is `(n - 1)`-connected, and `IsAcyclicBelow R K n` that the reduced homology of `K` with
coefficients in `R` vanishes in the degrees below `n - 1`.

## Complexes and posets

* `TopComb.InducedSubcomplexes.Complexes`: the inclusion of the induced subcomplex is an
  `n`-connected map (`isNConnected_restrictInclusion`), with the consequences
  `isConnBelow_fullSub_iff`, `isConnBelow_of_fullSub`, and `exists_homotopyEquiv_restrictInclusion`
  for contractible links.
* `TopComb.InducedSubcomplexes.Posets`: the same for a subset `A` of a poset `P` such that `P_{> x}`
  is highly connected for `x ∉ A` (`isNConnected_orderComplexMap_subtype`,
  `isConnBelow_orderComplex_iff`, `exists_homotopyEquiv_orderComplexMap_subtype`).
* `TopComb.InducedSubcomplexes.Acyclicity`: the forms for homology with coefficients in a ring
  (`isAcyclicBelow_fullSub_iff`, `isAcyclicBelow_of_fullSub`, `isAcyclicBelow_orderComplex_iff`).

## Cohen–Macaulay complexes

* `TopComb.InducedSubcomplexes.CohenMacaulay`: if every facet has `m` vertices in `A`, the
  Cohen–Macaulay property and the homotopy Cohen–Macaulay property pass to the induced subcomplex
  (`isCohenMacaulay_restrict`, `isHomotopyCohenMacaulay_restrict`).
* `TopComb.InducedSubcomplexes.Balanced`: the characterization of balanced Cohen–Macaulay complexes
  by the homology of the color-selected subcomplexes (`isCohenMacaulay_iff_colorSelected`), and the
  form for homotopy Cohen–Macaulay complexes (`isHomotopyCohenMacaulay_iff_colorSelected`), in which
  the links of dimension at least two have to be simply connected.
* `TopComb.InducedSubcomplexes.DoubleCone`, `TopComb.InducedSubcomplexes.ColorInflation`,
  `TopComb.InducedSubcomplexes.BalancedExample`: a balanced complex of dimension three that shows
  that this condition on the links cannot be omitted
  (`exists_balanced_not_isHomotopyCohenMacaulay`), and a balanced complex of dimension two that is
  Cohen–Macaulay over `ℤ` and not homotopy Cohen–Macaulay.

The example removes from a finite poset all elements with a contractible upper set.
-/

public section

open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.InducedSubcomplexes

/-- In a finite poset, all elements `x` for which `P_{> x}` is contractible can be removed at once
without changing the homotopy type of the order complex. -/
example {P : Type*} [PartialOrder P] [Finite P] [DecidableEq P] :
    Nonempty ((orderComplex {x : P // ¬ ContractibleSpace (orderComplex (Set.Ioi x)).Realization}
      ).Realization ≃ₕ (orderComplex P).Realization) := by
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_subtype
    (A := {x : P | ¬ ContractibleSpace (orderComplex (Set.Ioi x)).Realization})
    fun x hx => not_not.1 hx
  exact ⟨e⟩

end TopComb.InducedSubcomplexes
