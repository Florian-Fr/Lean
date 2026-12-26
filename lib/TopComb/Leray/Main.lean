module

public import TopComb.Leray.FractionalHelly
public import TopComb.Leray.Intersection
public import TopComb.Leray.JoinNumber
public import TopComb.Leray.LargeFaces
public import TopComb.Leray.TopologicalHelly

/-!
# Leray numbers and Helly theorems

This module collects the results on Leray numbers of finite simplicial complexes and on theorems of
Helly type. A complex is a family `S` of finite subsets of a linearly ordered set of vertices that
is closed under subsets (`IsLowerSet S`); the homology is that of the set-indexed chains of
`TopComb.SetChain`. The order only fixes signs (`TopComb.Leray.isLeray_congr_order`).

## Leray numbers

* `TopComb.Leray.IsLeray R d S`: the reduced homology of all induced subcomplexes of `S` with
  coefficients in `R` vanishes in the degrees `i ≥ d`; `TopComb.Leray.lerayNumber R S` is the least
  such `d`.
* `TopComb.Leray.isLeray_iff_link`: the equivalent condition on the homology of the links.
* `TopComb.Leray.lerayNumber_induced_le`, `TopComb.Leray.lerayNumber_link_le`: the Leray number does
  not increase for induced subcomplexes and links.
* `TopComb.Leray.IsLeray.mem_of_forall_card_le`: the Helly property: a set of vertices whose subsets
  with at most `d + 1` elements are faces is a face.
* `TopComb.Leray.lerayNumber_join`, `TopComb.Leray.lerayNumber_inter_le`,
  `TopComb.Leray.lerayNumber_union_le`: over a field, `L(X * Y) = L(X) + L(Y)`,
  `L(X ∩ Y) ≤ L(X) + L(Y)` and `L(X ∪ Y) ≤ L(X) + L(Y) + 1`.
* `TopComb.Leray.acyc_dualOn_iff`: combinatorial Alexander duality, for vanishing over a field.

## Collapsible complexes

* `TopComb.Leray.IsCollapsible.isLeray`: `d`-collapsible complexes are `d`-Leray over every
  commutative ring.
* `TopComb.Leray.isCollapsible_nerveFaces_of_convex`: Wegner's theorem: the nerve of finitely many
  convex sets in a real vector space of dimension `d` is `d`-collapsible.
* `TopComb.Leray.IsCollapsible.ncard_faces_le`, `TopComb.Leray.ncard_faces_nerveFaces_le_of_convex`:
  the upper bound theorem of Kalai and Eckhoff for the face numbers of `d`-collapsible complexes and
  for families of convex sets.
* `TopComb.Leray.card_le_choose_of_skew`: the skew version of Bollobás's theorem on set pairs.

## Theorems of Helly type

* `TopComb.Leray.isLeray_nerveFaces`: nerves of acyclic families of open sets are Leray complexes.
* `TopComb.Leray.topological_helly`: the topological Helly theorem for good covers;
  `TopComb.Leray.topological_helly_of_isAcyclicFamily` for homology cells,
  `TopComb.Leray.topological_helly_of_isZero` for open sets in general spaces, and
  `TopComb.Leray.topological_helly_of_iUnion_ne_univ` for open sets that do not cover a connected
  manifold.
* `TopComb.Leray.IsLeray.exists_eRk_compl_le`: the theorem of Kalai and Meshulam on a `d`-Leray
  complex that contains the independent sets of a matroid, with versions for good covers
  (`TopComb.Leray.exists_eRk_compl_le_of_contractibleSpace`) and for convex sets
  (`TopComb.Leray.exists_eRk_compl_le_of_convex`).
* `TopComb.Leray.topological_colorful_helly`, `TopComb.Leray.colorful_helly_of_convex`: the colorful
  Helly theorem for good covers and for convex sets.
* `TopComb.Leray.fractional_helly_of_convex`: the fractional Helly theorem for convex sets, with
  the optimal bound.
* `TopComb.Leray.exists_large_face_of_isLeray`, `TopComb.Leray.topological_fractional_helly`: the
  fractional Helly theorem for `d`-Leray complexes and for good covers, with some positive bound.
* `TopComb.Leray.exists_isBase_mem`: the matroid version of the topological Hall theorem, in
  homology.

Examples are in `TopComb.Examples.LerayNumbers`: simplices, their boundaries and joins, and open
intervals.
-/
