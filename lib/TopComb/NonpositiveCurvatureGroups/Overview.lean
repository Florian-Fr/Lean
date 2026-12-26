module

public import TopComb.NonpositiveCurvatureGroups.ClosedGeodesics
public import TopComb.NonpositiveCurvatureGroups.HyperbolicGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Fundamental groups of spaces of nonpositive curvature: overview

Let `X` be a complete length space of curvature at most `κ ≤ 0`, with finite distances, and let
`UniversalCover x₀` be its universal covering with the lifted metric.

**The universal covering.**

* `loopLength_eq_edist`, `edist_smul_basepointLift`: the infimum of the lengths of the loops in a
  class `g` is the distance of the base point `x̃` of the universal covering and `g x̃`; so the
  length metric of the fundamental group is the metric of the orbit of `x̃`.
* `contractibleSpace_universalCover`, `isEilenbergMacLaneSpaceOne_of_curvatureLE`: the universal
  covering is contractible, and `X` is a `K(π, 1)`.
* `existsUnique_isConstSpeedGeodesicOn`: every homotopy class of paths between two points contains a
  unique geodesic; `eVariationOn_le_of_isConstSpeedGeodesicOn`: it is a shortest path of the class.

**The fundamental group.**

* `subgroup_fundamentalGroup_eq_bot`, `not_isOfFinOrder_fundamentalGroup`: it is torsion free.
* `exists_isAxis_fundamentalGroup`: if `X` is compact, then every nontrivial element has an axis in
  the universal covering.
* `exists_mem_zpowers_of_commute_fundamentalGroup`: **Preissmann's theorem**, if `X` is compact and
  `κ < 0`, then two commuting elements belong to a cyclic subgroup.
* `nonempty_mulEquiv_int_of_commute`, `nonempty_mulEquiv_int_of_isSolvable`: if `X` is compact and
  `κ < 0`, then the nontrivial abelian and the nontrivial solvable subgroups are infinite cyclic.
* `isHyperbolicGroup_fundamentalGroup`: if `X` is compact and `κ < 0`, then the group is hyperbolic.

**Closed geodesics** (`IsClosedGeodesic`).

* `exists_isClosedGeodesic_joined`: if `X` is compact, then every free homotopy class of loops that
  are not contractible contains a closed geodesic.
* `IsClosedGeodesic.ofReal_le_eVariationOn`: a closed geodesic is a shortest loop in its class.
* `IsClosedGeodesic.length_eq_of_joined`, `IsClosedGeodesic.exists_flatAnnulus`,
  `IsClosedGeodesic.exists_eq_comp_add_of_joined`: closed geodesics in the same class have the same
  length and bound a flat annulus, and for `κ < 0` they agree up to a shift of the parameter.

**Example** at the end: a space homeomorphic to the torus has no length metric of curvature at most
`κ < 0` (`not_curvatureLE_of_homeomorph_torus`).
-/

@[expose] public section

open TauCeti Metric TopComb.LengthSpaces

namespace TopComb.NonpositiveCurvatureGroups

/-- **The torus has no metric of negative curvature**: a length space homeomorphic to the torus does
not have curvature at most `κ`, for any `κ < 0`. The fundamental group of the torus is abelian and
not cyclic. -/
theorem not_curvatureLE_of_homeomorph_torus {X : Type*} [MetricSpace X] [IsLengthSpace X] {κ : ℝ}
    (hκ : κ < 0) (e : X ≃ₜ Circle × Circle) : ¬ CurvatureLE κ X := by
  intro h
  have := e.symm.compactSpace
  have := (Circle.fundamentalGroupMulEquiv 1).toEquiv.nontrivial
  rcases subsingleton_or_subsingleton_of_homeomorph_prod hκ e 1 1 with h | h <;>
    exact not_subsingleton _ h

end TopComb.NonpositiveCurvatureGroups
