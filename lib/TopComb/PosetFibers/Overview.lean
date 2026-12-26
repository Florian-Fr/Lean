module

public import TopComb.PosetFibers.Complementation
public import TopComb.PosetFibers.Connected
public import TopComb.PosetFibers.HomologyCohenMacaulay
public import TopComb.PosetFibers.ProductProperPart
public import TopComb.PosetFibers.QuillenCohenMacaulay

/-!
# Fiber theorems for order complexes of posets: overview

Let `Δ(P)` be the order complex of a finite poset `P`, and let `f : P → Q` be a monotone map of
finite posets. This module imports the theorems that describe `Δ(P)` by `Δ(Q)` and the fibers
`f⁻¹(Q_{≤ q})`, and the formulas for lattices and products that follow from the same gluing
arguments. The actions of groups on the homology of posets and the partition lattice are in
`TopComb.PosetHomology.Overview`.

## Poset maps with highly connected fibers

The hypothesis is that for every `q` there is a number `n q` such that the chains in `f⁻¹(Q_{< q})`
have at most `n q` elements and `Δ(f⁻¹(Q_{≤ q}))` is `(n q - 1)`-connected.

* `TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin_of_isConnBelow`: **the poset fiber
  theorem** of A. Björner, M. L. Wachs and V. Welker. The complex `Δ(P)` is homotopy equivalent to
  `Δ(Q)` with the joins `Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})` attached at the vertices `q`. The version
  `TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin` assumes only that the inclusions of
  `Δ(f⁻¹(Q_{< q}))` into `Δ(f⁻¹(Q_{≤ q}))` are null-homotopic.
* `TopComb.nonempty_homotopyEquiv_wedge_fiberJoin`: if `Δ(Q)` is path-connected, this is a one-point
  wedge.
* `TopComb.nonempty_simplicialRedHom_orderComplex_equiv`: the theorem in homology over a commutative
  ring, where the homology of `Δ(f⁻¹(Q_{≤ q}))` vanishes in the degrees at most `n q - 1`.
  `TopComb.isAcyclicBelow_orderComplex_iff_fiberJoin`: the vanishing of the homology of `Δ(P)` below
  a given degree.

## Cohen–Macaulay posets

Let `f` be strictly monotone, and let every fiber `f⁻¹(Q_{≤ q})` have the dimension of `Q_{≤ q}`.

* `TopComb.isHomotopyCohenMacaulay_of_fibers` (D. Quillen): if `Q` and the fibers are homotopy
  Cohen–Macaulay, then `P` is homotopy Cohen–Macaulay.
* `TopComb.isCohenMacaulay_of_fibers` (K. Baclawski): the same for the Cohen–Macaulay property over
  a commutative ring.

## Lattices and products

* `TopComb.nonempty_homotopyEquiv_onePointWedge_suspension`: if the faces of a complex have at most
  one vertex in a finite set `F` and the faces without vertices in `F` form a contractible complex,
  then the complex is homotopy equivalent to the wedge of the suspensions of the links of the
  vertices in `F`.
* `TopComb.nonempty_homotopyEquiv_wedge_isCompl` (A. Björner, J. W. Walker): **the homotopy
  complementation formula** for an element `z` of a finite lattice, different from the least and
  the greatest element, whose complements form an antichain. If `z` has no complement, the order
  complex of the proper part of the lattice is contractible
  (`TopComb.contractibleSpace_fullSub_of_forall_not_isCompl`).
* `TopComb.nonempty_homotopyEquiv_suspension_join_prod` (J. W. Walker): the order complex of the
  proper part of a product is homotopy equivalent to the suspension of the join of the order
  complexes of the proper parts of the factors.

## Example

The last theorem of this module shows that the order complex of the proper part of the product of
two chains with three elements is contractible, since the element in the middle has no complement.
-/

public section

open TauCeti TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

open Nerve

/-- The order complex of the proper part of the product of two chains with three elements is
contractible. This product is the lattice of the divisors of `p² q²` for two primes `p` and `q`. -/
theorem contractibleSpace_fullSub_prod_fin_three : ContractibleSpace (Poly (fullSub
    (orderComplex (Fin 3 × Fin 3)).toPreAbstractSimplicialComplex {y | y ≠ ⊥ ∧ y ≠ ⊤})) :=
  contractibleSpace_fullSub_of_forall_not_isCompl (z := ((1, 1) : Fin 3 × Fin 3)) (by decide)
    (by decide) fun y => by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      revert y
      decide

end TopComb
