module

public import TopComb.FixedPointTheorems.CyclicActions
public import TopComb.FixedPointTheorems.FinitePosets
public import TopComb.FixedPointTheorems.SimplicialMaps
public import TopComb.FixedPointTheorems.SphereSperner

/-!
# Fixed point and antipodality theorems: overview

The theorems of Brouwer, Borsuk and Lefschetz are in `TopComb.BorsukUlam`,
`TopComb.BorsukUlamBrouwer` and `TopComb.LefschetzFixedPoint.Overview`. The modules of this folder
contain the forms in which they are used in combinatorics.

## The Lefschetz number on reduced homology

* `TopComb.reducedLefschetzNumber`: `Λ(f) = ∑ (-1)ⁿ tr (f | H̃ₙ(X; k))`;
  `TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one`: the Lefschetz number is `Λ(f) + 1`.
* `TopComb.reducedLefschetzNumber_realizationMap_add_one`: the Hopf trace formula, with the numbers
  of the invariant faces of a simplicial map whose orientation is preserved and reversed.
* `TopComb.reducedLefschetzNumber_realizationMap_eq_reducedEulerChar`,
  `TopComb.reducedLefschetzNumber_orderComplexMap`: `Λ` as the reduced Euler characteristic of the
  subcomplex of the fixed faces, and as a Möbius number.
* `TauCeti.IsTriangulable.exists_isFixedPt_of_reducedLefschetzNumber_ne_neg_one`,
  `TauCeti.IsTriangulable.exists_isFixedPt_of_homotopic_const`,
  `TauCeti.IsTriangulable.exists_isFixedPt_of_forall_isZero`: fixed points of maps of compact
  triangulable spaces.

## Posets

* `TopComb.existsUnique_apply_eq_of_monotone_of_isAntichain`: pairwise incomparable fixed points of
  an order-preserving map of a finite acyclic poset.
* `TopComb.card_fixedPointFree_orderIso_booleanAlgebra`: the automorphisms without fixed points of
  the proper part of a finite Boolean algebra.

## Colorings and cyclic actions

* `TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere`: Sperner's lemma for spheres.
* `TopComb.not_exists_odd_map_of_forall_isZero_reducedSingularHomology` (J. W. Walker): there is no
  antipodal map to `Sᵈ` from a space with involution that is acyclic modulo `2` through degree `d`.
* `TopComb.exists_forall_iterate_eq_of_isConnBelow` (I. Bárány, S. B. Shlosman, A. Szűcs): maps to
  `ℝⁿ` that are constant on an orbit of a map of prime order.

## Example

A contractible space with an involution, for instance the space of all sequences of real numbers
different from `0` in which almost all terms are `0`, has no antipodal map to a sphere of finite
dimension: `TopComb.not_exists_odd_map_of_contractibleSpace`.
-/

@[expose] public section

open TauCeti TopComb.Examples Function

namespace TopComb

/-- A contractible space with an involution `ν` has no map to a sphere `Sᵈ` with
`f(ν(x)) = -f(x)`. -/
theorem not_exists_odd_map_of_contractibleSpace {X : Type} [TopologicalSpace X]
    [ContractibleSpace X] {ν : X → X} (hν : Continuous ν) (hi : Involutive ν) (d : ℕ) :
    ¬ ∃ f : X → Sphere d, Continuous f ∧ ∀ x, f (ν x) = -f x :=
  not_exists_odd_map_of_forall_isZero_reducedSingularHomology
    (fun j _ => isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ j) hν hi

end TopComb
