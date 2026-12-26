module

public import TopComb.SimplicialTopology.BallQuotient
public import TopComb.SimplicialTopology.BettiNumbers
public import TopComb.SimplicialTopology.ConesAndSuspensions
public import TopComb.SimplicialTopology.GradedPosets
public import TopComb.SimplicialTopology.HomologyAndConnectivity
public import TopComb.SimplicialTopology.JoinConnectivity
public import TopComb.SimplicialTopology.JoinRealization
public import TopComb.SimplicialTopology.LowDegreeHomology
public import TopComb.SimplicialTopology.OrderComplexProducts
public import TopComb.SimplicialTopology.ReducedHomology
public import TopComb.SimplicialTopology.SkeletonEmbedding
public import TopComb.SimplicialTopology.SphereExtensions

/-!
# Basic topology of simplicial complexes: overview

The general facts on simplicial complexes, their spaces and their homology that are collected in
Section 9 of A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, for complexes that
may be infinite. All names are in the namespace `TopComb.SimplicialTopology`.

## Spaces

* `ballQuotientHomeomorph`: the quotient of the ball `B^d` by its boundary is the sphere `S^d`, for
  `d ≥ 1`.
* `joinRealizationHomeomorph`: the space of the join of two complexes is the join of their spaces,
  if one of the two spaces is locally compact.
* `coneRealizationHomeomorph`, `suspensionRealizationHomeomorph`: cones and suspensions of
  complexes, without a condition.
* `nonempty_ballJoinSphereHomeomorph`, `nonempty_ballJoinBallHomeomorph`: joins with balls.
* `not_injective_realization_skeleton`: the theorem of van Kampen and Flores for the space of the
  `d`-skeleton of the simplex with `2d + 3` vertices.

## Partially ordered sets

* `IsPureOfRank`, `IsPureOfRank.bijOn_height`: the rank function of a pure poset;
  `isPureOfRank_face_iff`: pure complexes and pure face posets.
* `orderComplexProdHomeomorphOfLocallyCompact`: the order complex of a product.
* `sumLexJoinHomeomorph`, `prodIoiHomeomorph`, `prodIooHomeomorph`: the order complexes of an ordinal
  sum, of the elements above an element of a product, and of an open interval of a product.

## Homology

* `ReducedHomology`: the reduced homology of a complex, graded by the number of vertices;
  `nonempty_homology_zero_equiv`, `nonempty_homology_succ_equiv`: the unreduced homology.
* `nonempty_redHom_zero_equiv`, `connectedComponentsEquiv`: degree zero and the connected components.
* `nonempty_reducedHomology_join_equiv`: the Künneth theorem for joins.
* `finrank_homology_int`, `sum_card_faces_eq_sum_finrank_homology`: Betti numbers and the
  Euler–Poincaré formula.
* `nonempty_reducedHomology_equiv_of_homotopyEquiv`: homotopy invariance.

## Homotopy

* `connGE_iff_forall_extension`: connectivity and the extension of maps from spheres to balls.
* `connGE_join`: the connectivity of joins.
* `isConnBelow_iff_isAcyclicBelow_int`, `contractibleSpace_iff_isAcyclicBelow_int`,
  `nonempty_homotopyEquiv_sphereWedge_of_reducedHomology`: the theorems of Hurewicz and Whitehead
  for complexes.
* `connGE_iff_homotopyEquiv_sphereWedge`: the `(d - 1)`-connected complexes of dimension `d` are the
  wedges of `d`-spheres.

## Example

At the end of this file: for a complex `K` with two vertices the join `K * K` is connected, and the
join of two copies of `K * K` is `2`-connected. If `K` has no edge, then `K * K` is a cycle with four
edges.
-/

public section

open AbstractSimplicialComplex

namespace TopComb.SimplicialTopology

/-- The join of four complexes with two vertices is `2`-connected. -/
example (K : AbstractSimplicialComplex (Fin 2)) :
    ConnGE ((K.join K).join (K.join K)).Realization 2 :=
  have h : ConnGE K.Realization (-1) := connGE_neg_one_iff.2 ⟨K.vertex 0⟩
  have h' : ConnGE (K.join K).Realization 0 := connGE_join h h
  connGE_join h' h'

end TopComb.SimplicialTopology
