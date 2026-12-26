module

public import TopComb.PosetFibers.Complementation
public import TopComb.PosetFibers.Connected
public import TopComb.PosetFibers.HomologyCohenMacaulay
public import TopComb.PosetFibers.ProductProperPart
public import TopComb.PosetFibers.QuillenCohenMacaulay
public import TopComb.PosetHomology.BooleanRankSelection
public import TopComb.PosetHomology.CrapoComplementation
public import TopComb.PosetHomology.PartitionLatticeLie

/-!
# Fiber theorems, complementation and group actions for order complexes of posets

This module imports the results on poset maps with highly connected fibers, on the complements in a
lattice, and on the representations of finite groups on the homology of posets. The order complex of
a poset `P` is `Δ(P)`, and `f : P → Q` is a poset map between finite posets.

## Maps with highly connected fibers

* `TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin` (Björner, Wachs, Welker): if every fiber
  `f⁻¹(Q_{≤ q})` is `ℓ(f⁻¹(Q_{< q}))`-connected, then `Δ(P)` is homotopy equivalent to `Δ(Q)` with
  the joins `Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})` attached at the points `q`. If `Δ(Q)` is connected, this
  is a wedge: `TopComb.nonempty_homotopyEquiv_wedge_fiberJoin`.
* `TopComb.nonempty_simplicialRedHom_orderComplex_equiv`: the homology of `Δ(P)`, if the fibers have
  no homology in the corresponding degrees.
* `TopComb.isHomotopyCohenMacaulay_of_fibers` (Quillen) and `TopComb.isCohenMacaulay_of_fibers`
  (Baclawski): the Cohen–Macaulay property of `P` follows from that of `Q` and of the fibers.

## Complements in lattices and products

* `TopComb.nonempty_homotopyEquiv_wedge_isCompl` (Björner, Walker): the homotopy complementation
  formula. A lattice in which an element has no complement is contractible after the removal of `⊥`
  and `⊤`: `TopComb.contractibleSpace_fullSub_of_forall_not_isCompl`.
* `TopComb.mu_bot_top_eq_sum_isCompl` (Crapo): the complementation theorem for the Möbius function.
* `TopComb.nonempty_homotopyEquiv_suspension_join_prod` (Walker): the proper part of a product.

## Group actions

* `TopComb.sum_trace_redHom_map`: the Hopf trace formula.
* `TopComb.sum_character_posetHomologyRep_eq_mu`: the alternating sum of the characters of a finite
  group on the homology of the proper part of a poset is the Möbius number of the fixed points.
* `TopComb.character_rankSelected` (Stanley): the character on the homology of a rank-selected
  subposet as an alternating sum.
* `TopComb.finrank_booleanRankSelected`: the homology of a rank-selected Boolean lattice has the
  number of the permutations with a given descent set as dimension.

## The partition lattice

* `TopComb.character_partitionHomologyRep` (Hanlon, Stanley): the character of the symmetric group.
* `TopComb.partitionHomologyRepStabilizerEquiv`: the restriction to the stabilizer of a point is the
  regular representation.
* `TopComb.nonempty_iso_sign_tensor_ind`: the representation is the tensor product of the sign with
  the representation that is induced from a faithful character of a cyclic group of order `n`.
* `TopComb.multilinearLieEquivDual_multilinearLieRep`: over every commutative ring, the dual of the
  homology, tensored with the sign, is the multilinear part of the free Lie algebra.

## Examples

The last two theorems of this module are small examples: a value of the character for the partitions
of four points, and the dimension of the homology for the one-element subsets of three points.
-/

@[expose] public section

open TopComb.SetChain

namespace TopComb

/-- The character of the symmetric group on the homology of the partitions of four points has the
value `μ(2) · 2 = -2` at the permutation `(0 1)(2 3)`. -/
theorem character_partitionHomologyRep_fin_four :
    (partitionHomologyRep ℚ (Fin 4) 1).character (Equiv.swap 0 1 * Equiv.swap 2 3) = -2 := by
  have h (x : Fin 4) :
      Function.minimalPeriod (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm _) x = 2 := by
    refine Function.minimalPeriod_eq_prime (isPeriodicPt_perm_iff.2 ?_) ?_
    · revert x
      decide
    · change ¬(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm _) x = x
      revert x
      decide
  rw [character_partitionHomologyRep ℚ (Nat.card_fin 4) h, Nat.card_fin,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

/-- The order complex of the one-element subsets of a set with three points consists of three
points. The dimension of its reduced homology in degree `0` is the number of the permutations of three
letters with the descent set `{1}`, which is `2`. -/
theorem finrank_booleanRankSelected_fin_three : Module.finrank ℚ
    (RedHom ℚ (augFaces (linearOrderComplex {A : Finset (Fin 3) // A.card ∈ ({1} : Finset ℕ)})) 0) =
      2 := by
  rw [finrank_booleanRankSelected ℚ (by decide) rfl]
  decide

end TopComb
