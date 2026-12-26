module

public import TopComb.PosetProducts.EquivariantFiber
public import TopComb.PosetProducts.ProductHomology

/-!
# Joins and products of posets: overview

The order complex of a poset `P` is `Δ(P)`, its reduced homology `H̃_d(P)`.

## Joins

* `TopComb.PosetProducts.exists_redHomJoinEquiv`: the Künneth theorem for joins, with the explicit
  map: `⨁_{i + j = d} H̃_i(K) ⊗ H̃_j(L) ≅ H̃_{d + 1}(K * L)`, if the homology of `K` is projective;
  `TopComb.PosetProducts.nonempty_simplicialRedHom_join_equiv` for simplicial complexes and
  `TopComb.PosetProducts.finrank_simplicialRedHom_join` for the dimensions over a field.
* `TopComb.PosetProducts.joinKunnethShortComplex_shortExact`,
  `TopComb.PosetProducts.nonempty_joinKunnethShortComplex_splitting`: the exact sequence with the
  torsion products over a principal ideal domain, and its splitting.
* `TopComb.PosetProducts.nonempty_simplicialRedHom_suspension_equiv`: suspensions.

## Ordinal sums and products

* `TopComb.PosetProducts.nonempty_simplicialRedHom_sumLex_equiv`: the homology of ordinal sums.
* `TopComb.PosetProducts.nonempty_homotopyEquiv_suspension_join_Ioo`,
  `TopComb.PosetProducts.nonempty_simplicialRedHom_prod_Ioo_equiv`,
  `TopComb.PosetProducts.finrank_simplicialRedHom_prod_Ioo`: the proper part of a product of bounded
  posets.
* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod`,
  `TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod_Ioo_iff`: Cohen–Macaulay products, and
  the proper parts of products. The homotopy versions have names with `isHomotopyCohenMacaulay`.
* `TopComb.PosetProducts.reducedEulerChar_sumLex`,
  `TopComb.PosetProducts.reducedEulerChar_eq_sub_sum_fibers`: Euler characteristics of ordinal sums
  and of the fibers of a poset map.

## Segre products and Rees products

* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_face`: the poset of the nonempty chains of a
  Cohen–Macaulay poset.
* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct`,
  `TopComb.PosetProducts.isCohenMacaulay_orderComplex_reesProduct`: the theorems of Björner and
  Welker, also in the homotopy versions.
* `TopComb.PosetProducts.nonempty_homotopyEquiv_sphereBouquet_booleanRees`,
  `TopComb.PosetProducts.finrank_simplicialRedHom_booleanRees`: the Rees product of a Boolean
  lattice and a chain, and the numbers of permutations without fixed points.

## Group actions

* `TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep`: the fiber theorem in homology
  for group actions, over fields of characteristic zero.

## Examples

The examples at the end of this file are: the Rees products for the subsets of sets with three and
with four elements, the poset of the pairs of nonempty subsets of the same size, and the proper part
of the product of a lattice of subspaces and a partition lattice.
-/

public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.PosetProducts

/-- Two permutations of three elements have no fixed point: the Rees product of the nonempty
subsets of a set with three elements and a chain with three elements is homotopy equivalent to a
wedge of two spheres of dimension two. -/
example : Nonempty ((orderComplex (BooleanRees (Fin 3))).Realization ≃ₕ
    TopCat.sphereBouquet 2 2) :=
  nonempty_homotopyEquiv_sphereBouquet_booleanRees (Fintype.card_fin 3)

/-- For a set with four elements, the homology in degree three has dimension nine. -/
example : Module.finrank ℚ (simplicialRedHom ℚ
    (orderComplex (BooleanRees (Fin 4))).toPreAbstractSimplicialComplex 3) = 9 :=
  (finrank_simplicialRedHom_booleanRees ℚ (Fintype.card_fin 4)).2

/-- The poset of the pairs `(S, T)` of nonempty subsets of a set with `n + 1` elements such that `S`
and `T` have the same number of elements is homotopy Cohen–Macaulay. It is the Segre product of two
copies of the poset of the nonempty subsets. -/
example (n : ℕ) : IsHomotopyCohenMacaulay (orderComplex
    (segreProduct (fun S : {S : Finset (Fin (n + 1)) // S.Nonempty} => S.1.card - 1)
      fun T : {T : Finset (Fin (n + 1)) // T.Nonempty} =>
        T.1.card - 1)).toPreAbstractSimplicialComplex := by
  have h (S : {S : Finset (Fin (n + 1)) // S.Nonempty}) : S.1.card - 1 ≤ n := by
    have := S.1.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  exact isHomotopyCohenMacaulay_orderComplex_segreProduct
    isHomotopyCohenMacaulay_orderComplex_nonempty_finset
    isHomotopyCohenMacaulay_orderComplex_nonempty_finset
    (isPure_orderComplex_of_exists_card isHomotopyCohenMacaulay_orderComplex_nonempty_finset
      strictMono_card_sub_one h (exists_card_eq_nonempty_finset (Fintype.card_fin (n + 1))))
    strictMono_card_sub_one h strictMono_card_sub_one h

open Classical in
/-- The proper part of the product of the lattice of the subspaces of a finite vector space `V` and
the partition lattice of a finite set `W` is homotopy Cohen–Macaulay. -/
example (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [Finite V] [Finite W] :
    IsHomotopyCohenMacaulay (orderComplex
      (Set.Ioo (⊥ : Submodule K V × Setoid W) ⊤)).toPreAbstractSimplicialComplex := by
  have := isAtomistic_setoid (V := W)
  have h₁ := isHomotopyCohenMacaulay_orderComplex_geometricLattice (Submodule K V)
  have h₂ := isHomotopyCohenMacaulay_orderComplex_geometricLattice (Setoid W)
  have e (L : Type) [PartialOrder L] [BoundedOrder L] :
      {x : L | x ≠ ⊥ ∧ x ≠ ⊤} = Set.Ioo ⊥ ⊤ := setOf_ne_bot_ne_top_eq_Ioo
  refine isHomotopyCohenMacaulay_orderComplex_prod_Ioo_iff.2 ⟨?_, ?_⟩
  · rw [← e]
    exact h₁
  · rw [← e]
    exact h₂

end TopComb.PosetProducts
