module

public import TopComb.NonpositiveCurvatureGroups.CoveringPaths
public import TopComb.NormalBalls.Geodesics
public import TopComb.LengthSpaces.Hadamard
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.EilenbergMacLane
import TopComb.Convex.CATZero
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Universal coverings of spaces of nonpositive curvature

Let `X` be a complete length space of curvature at most `κ ≤ 0`, with finite distances.

* `semilocallySimplyConnectedSpace_of_curvatureLE`: `X` is semilocally simply connected, so
  TauCeti's `UniversalCover x₀` is a universal covering. This holds for every `κ`, and `X` need not
  be complete.
* `isCATZeroSpace_universalCover`, `contractibleSpace_universalCover`: the universal covering is a
  complete CAT(0) space; it is contractible.
* `isAspherical_of_curvatureLE`: `X` is a `K(π, 1)`.
* `subgroup_eq_bot_of_finite`, `not_isOfFinOrder_of_ne_one`: a group that acts freely by isometries
  on a complete CAT(0) space has no nontrivial finite subgroups, by the fixed point theorem of
  F. Bruhat and J. Tits. In particular this holds for the fundamental group of `X`
  (`subgroup_fundamentalGroup_eq_bot`, `not_isOfFinOrder_fundamentalGroup`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 9.2 and 9.3.
-/

@[expose] public section

open Set TauCeti TopComb.LengthStructures TopComb.LengthSpaces TopComb.MetricCoverings

namespace TopComb.NonpositiveCurvatureGroups

/-! ### Groups that act freely -/

section Groups

variable {G E : Type*} [Group G] [MetricSpace E] [IsCATZeroSpace E] [CompleteSpace E] [Nonempty E]
  [MulAction G E] [IsIsometricSMul G E]

include E in
/-- **A group that acts freely by isometries on a complete CAT(0) space has no nontrivial finite
subgroups.** -/
theorem subgroup_eq_bot_of_finite (hfree : ∀ (g : G) (x : E), g • x = x → g = 1) (H : Subgroup G)
    [Finite H] : H = ⊥ := by
  have : IsIsometricSMul H E := ⟨fun g => isometry_smul E (g : G)⟩
  obtain ⟨x, hx⟩ := nonempty_fixedPoints_of_finite (G := H) (X := E)
  exact (Subgroup.eq_bot_iff_forall H).2 fun g hg => hfree g x (hx ⟨g, hg⟩)

include E in
/-- **A group that acts freely by isometries on a complete CAT(0) space is torsion free.** -/
theorem not_isOfFinOrder_of_ne_one (hfree : ∀ (g : G) (x : E), g • x = x → g = 1) {g : G}
    (hg : g ≠ 1) : ¬ IsOfFinOrder g := fun h => by
  have : Finite (Subgroup.zpowers g) := finite_zpowers.2 h
  exact hg (Subgroup.zpowers_eq_bot.1 (subgroup_eq_bot_of_finite hfree _))

end Groups

/-! ### The universal covering -/

section UniversalCovering

variable {X : Type*} [MetricSpace X]

/-- **Spaces of curvature bounded above are semilocally simply connected**, because small balls are
contractible. -/
theorem semilocallySimplyConnectedSpace_of_curvatureLE (κ : ℝ) [CurvatureLE κ X] :
    SemilocallySimplyConnectedSpace X :=
  have := NormalBalls.CurvatureLE.curvatureBoundedAbove (X := X) κ
  have := NormalBalls.CurvatureBoundedAbove.stronglyLocallyContractibleSpace (X := X)
  inferInstance

/-- The fundamental group acts freely on the universal covering. -/
theorem eq_one_of_smul_eq {X : Type*} [TopologicalSpace X] {x₀ : X} (g : FundamentalGroup X x₀)
    (x : UniversalCover x₀) (h : g • x = x) : g = 1 :=
  isCancelSMul_iff_eq_one_of_smul_eq.1 inferInstance g x h

variable [IsLengthSpace X]

/-- The nontrivial elements of the fundamental group move a point of the universal covering by at
least a positive number, which depends on the point. -/
theorem exists_pos_forall_le_dist_smul_universalCover [SemilocallySimplyConnectedSpace X] {x₀ : X}
    (x : UniversalCover x₀) :
    ∃ r > 0, ∀ g : FundamentalGroup X x₀, g ≠ 1 → r ≤ dist x (g • x) := by
  obtain ⟨U, hU, h⟩ := (isQuotientCoveringMap_proj x₀).disjoint x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun g hg => not_lt.1 fun hlt => hg (h g ⟨g • x, ⟨x, mem_of_mem_nhds hU, rfl⟩, ?_⟩)⟩
  exact hrU (Metric.mem_ball'.2 hlt)

variable [CompleteSpace X] {κ : ℝ}

/-- **The universal covering of a complete space of nonpositive curvature is a CAT(0) space**
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 9.2). It is complete
by `completeSpace_universalCover`. -/
theorem isCATZeroSpace_universalCover [SemilocallySimplyConnectedSpace X] (hκ : κ ≤ 0)
    [CurvatureLE κ X] (x₀ : X) : IsCATZeroSpace (UniversalCover x₀) :=
  have := CurvatureLE.mono_curvature (X := X) hκ
  isCATSpace_zero_iff.1 (isCATSpace_universalCover x₀ le_rfl)

/-- **The universal covering of a complete space of nonpositive curvature is contractible.** -/
theorem contractibleSpace_universalCover [SemilocallySimplyConnectedSpace X] (hκ : κ ≤ 0)
    [CurvatureLE κ X] (x₀ : X) : ContractibleSpace (UniversalCover x₀) :=
  have := isCATZeroSpace_universalCover hκ x₀
  contractibleSpace_of_catZero (UniversalCover.basepointLift x₀ : UniversalCover x₀)

/-- **Complete spaces of nonpositive curvature are aspherical**: all homotopy groups in dimensions
at least two are trivial. -/
theorem isAspherical_of_curvatureLE (hκ : κ ≤ 0) [CurvatureLE κ X] (x₀ : X) :
    IsAspherical X x₀ := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  have : Nonempty X := ⟨x₀⟩
  have : PathConnectedSpace X := IsLengthSpace.pathConnectedSpace
  have := contractibleSpace_universalCover hκ x₀
  exact (UniversalCover.isAspherical_iff x₀).2 fun n => inferInstance

/-- **A complete space of nonpositive curvature is a `K(π, 1)` of its fundamental group.** -/
theorem isEilenbergMacLaneSpaceOne_of_curvatureLE (hκ : κ ≤ 0) [CurvatureLE κ X] (x₀ : X) :
    IsEilenbergMacLaneSpaceOne (FundamentalGroup X x₀) X x₀ :=
  (isAspherical_of_curvatureLE hκ x₀).isEilenbergMacLaneSpaceOne_fundamentalGroup

/-- **The fundamental group of a complete space of nonpositive curvature has no nontrivial finite
subgroups** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Corollary 9.3.2). -/
theorem subgroup_fundamentalGroup_eq_bot (hκ : κ ≤ 0) [CurvatureLE κ X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) [Finite H] : H = ⊥ :=
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have := isCATZeroSpace_universalCover hκ x₀
  subgroup_eq_bot_of_finite (E := UniversalCover x₀) eq_one_of_smul_eq H

/-- **The fundamental group of a complete space of nonpositive curvature is torsion free.** -/
theorem not_isOfFinOrder_fundamentalGroup (hκ : κ ≤ 0) [CurvatureLE κ X] {x₀ : X}
    {g : FundamentalGroup X x₀} (hg : g ≠ 1) : ¬ IsOfFinOrder g :=
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have := isCATZeroSpace_universalCover hκ x₀
  not_isOfFinOrder_of_ne_one (E := UniversalCover x₀) eq_one_of_smul_eq hg

theorem isMulTorsionFree_fundamentalGroup (hκ : κ ≤ 0) [CurvatureLE κ X] (x₀ : X) :
    IsMulTorsionFree (FundamentalGroup X x₀) :=
  .of_not_isOfFinOrder fun _ hg => not_isOfFinOrder_fundamentalGroup hκ hg

end UniversalCovering

end TopComb.NonpositiveCurvatureGroups
