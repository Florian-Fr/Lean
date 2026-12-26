module

public import TopComb.MetricCoverings.Quotients
public import TopComb.MetricCoverings.LocalProperties
public import TopComb.LengthSpaces.CartanHadamard
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.UniversalCover
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Regular
import TauCeti.Topology.SeparatedMap

/-!
# Universal coverings of length spaces

Let `X` be a length space with finite distances that is semilocally simply connected, and let `x₀`
be a point of `X`. TauCeti's `UniversalCover x₀` is a simply connected covering space of `X`. It
gets the lifted metric (`universalCoverMetricSpace`), which is an instance in the scope
`TopComb.MetricCoverings`; its topology is by definition the topology of `UniversalCover x₀`.

* `isLocalIsometry_proj`: the projection is a local isometry.
* `isIsometricSMul_fundamentalGroup`: the fundamental group acts on the universal covering by
  isometries; the action is free with discrete orbits, and `X` is the space of orbits
  (`isMetricOrbitMap_proj`).
* `completeSpace_universalCover`, `curvatureLE_universalCover`, `isCATSpace_universalCover`: if
  `X` is complete of curvature at most `κ ≤ 0`, then the universal covering is a CAT(κ) space.
* `exists_isometryEquiv_universalCover`: every simply connected covering of `X` that is a local
  isometry is isometric to `UniversalCover x₀`.
* `exists_isometryEquiv_of_simplyConnectedSpace`: a covering of a simply connected length space
  that is a local isometry is an isometry.
* `isRegular_of_simplyConnectedSpace`: universal coverings are regular.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.4.2.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthStructures TopComb.LengthSpaces
open scoped ENNReal NNReal Topology

namespace TopComb.MetricCoverings

/-! ### Simply connected coverings -/

/-- **Universal coverings are regular** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Section 3.4.2). -/
theorem isRegular_of_simplyConnectedSpace {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [PathConnectedSpace X] {p : E → X}
    (hp : IsCoveringMap p) : Deck.IsRegular p := by
  obtain ⟨e⟩ : Nonempty E := inferInstance
  refine (IsCoveringMap.isRegular_iff_normal_range hp ⟨e, mem_singleton _⟩).2 ?_
  have h : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (rfl : p e = p e)).range.Normal := by
    rw [TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton]
    infer_instance
  exact h

/-- **Coverings of simply connected length spaces are isometries**: a covering map from a connected
length space to a simply connected length space that preserves the length of curves is an
isometry. -/
theorem exists_isometryEquiv_of_simplyConnectedSpace {E X : Type*} [EMetricSpace E]
    [EMetricSpace X] [IsLengthSpace E] [IsLengthSpace X] [PathConnectedSpace E]
    [SimplyConnectedSpace X] {f : E → X} (hc : IsCoveringMap f) (hf : IsArcwiseIsometry f) :
    ∃ e : E ≃ᵢ X, ⇑e = f := by
  have hb := bijective_of_isCoveringMap hc
  let e : E ≃ₜ X := (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hc.continuous hc.isOpenMap
  exact ⟨⟨e.toEquiv, hf.isometry_homeomorph (e := e)⟩, rfl⟩

/-! ### The metric of the universal covering -/

section UniversalCover

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] [SemilocallySimplyConnectedSpace X]

/-- The projection of the universal covering of a length space is a covering map. -/
theorem isCoveringMap_proj (x₀ : X) :
    IsCoveringMap (UniversalCover.proj : UniversalCover x₀ → X) :=
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  UniversalCover.isCoveringMap x₀

/-- **The metric of the universal covering** of a length space `X` is the length metric lifted from
`X`. -/
@[reducible]
noncomputable def universalCoverMetricSpace (x₀ : X) : MetricSpace (UniversalCover x₀) :=
  haveI : T2Space (UniversalCover x₀) := (isCoveringMap_proj x₀).t2Space
  haveI : PathConnectedSpace (UniversalCover x₀) := UniversalCover.pathConnectedSpace x₀
  liftMetricSpace UniversalCover.proj (isCoveringMap_proj x₀).isLocalHomeomorph

attribute [scoped instance] universalCoverMetricSpace

variable (x₀ : X)

instance isLengthSpace_universalCover : IsLengthSpace (UniversalCover x₀) :=
  have : T2Space (UniversalCover x₀) := (isCoveringMap_proj x₀).t2Space
  have : PathConnectedSpace (UniversalCover x₀) := UniversalCover.pathConnectedSpace x₀
  isLengthSpace_liftMetricSpace (isCoveringMap_proj x₀).isLocalHomeomorph

/-- The projection of the universal covering is a local isometry. -/
theorem isLocalIsometry_proj :
    IsLocalIsometry (UniversalCover.proj : UniversalCover x₀ → X) :=
  have : T2Space (UniversalCover x₀) := (isCoveringMap_proj x₀).t2Space
  have : PathConnectedSpace (UniversalCover x₀) := UniversalCover.pathConnectedSpace x₀
  isLocalIsometry_liftMetricSpace (isCoveringMap_proj x₀).isLocalHomeomorph

instance simplyConnectedSpace_universalCover : SimplyConnectedSpace (UniversalCover x₀) :=
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  UniversalCover.simplyConnectedSpace x₀

/-- The fibres of the projection of the universal covering are the orbits of the fundamental
group. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap
    (UniversalCover.proj : UniversalCover x₀ → X) (FundamentalGroup X x₀) :=
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  have : PathConnectedSpace X :=
    ⟨⟨x₀⟩, fun x y => joined_of_edist_ne_top (edist_ne_top x y)⟩
  UniversalCover.isQuotientCoveringMap

/-- **The fundamental group acts on the universal covering by isometries** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Section 3.4.2). -/
instance isIsometricSMul_fundamentalGroup :
    IsIsometricSMul (FundamentalGroup X x₀) (UniversalCover x₀) :=
  (isQuotientCoveringMap_proj x₀).isIsometricSMul (isLengthMetric_self _) (isLocalIsometry_proj x₀)

/-- **A length space is the quotient of its universal covering by the fundamental group**, with the
distance of orbits. -/
theorem isMetricOrbitMap_proj : IsMetricOrbitMap (FundamentalGroup X x₀)
    (UniversalCover.proj : UniversalCover x₀ → X) :=
  (isQuotientCoveringMap_proj x₀).isMetricOrbitMap (isLocalIsometry_proj x₀).isArcwiseIsometry

instance completeSpace_universalCover [CompleteSpace X] : CompleteSpace (UniversalCover x₀) :=
  completeSpace_of_isCoveringMap (isCoveringMap_proj x₀) (isLocalIsometry_proj x₀).isArcwiseIsometry

instance locallyCompactSpace_universalCover [LocallyCompactSpace X] :
    LocallyCompactSpace (UniversalCover x₀) := (isLocalIsometry_proj x₀).locallyCompactSpace

theorem curvatureLE_universalCover (κ : ℝ) [CurvatureLE κ X] : CurvatureLE κ (UniversalCover x₀) :=
  (isLocalIsometry_proj x₀).curvatureLE κ

theorem curvatureGE_universalCover (κ : ℝ) [CurvatureGE κ X] : CurvatureGE κ (UniversalCover x₀) :=
  (isLocalIsometry_proj x₀).curvatureGE κ

/-- **The universal covering of a complete space of nonpositive curvature is a CAT(κ) space.** -/
theorem isCATSpace_universalCover [CompleteSpace X] {κ : ℝ} [CurvatureLE κ X] (hκ : κ ≤ 0) :
    IsCATSpace κ (UniversalCover x₀) :=
  have := curvatureLE_universalCover x₀ κ
  isCATSpace_of_simplyConnectedSpace hκ

/-- **Uniqueness of the universal covering as a length space**: a simply connected length space `E`
with a covering map to `X` that preserves the length of curves is isometric to `UniversalCover x₀`,
over `X`. -/
theorem exists_isometryEquiv_universalCover {E : Type*} [EMetricSpace E] [IsLengthSpace E]
    [SimplyConnectedSpace E] {f : E → X} (hc : IsCoveringMap f) (hf : IsArcwiseIsometry f) {e : E}
    (he : f e = x₀) :
    ∃ h : E ≃ᵢ UniversalCover x₀, h e = UniversalCover.basepointLift x₀ ∧
      UniversalCover.proj ∘ h = f := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  have : LocallyPathConnectedSpace E := locallyPathConnectedSpace_of_isLengthSpace
  have : LocallyPathConnectedSpace (UniversalCover x₀) := locallyPathConnectedSpace_of_isLengthSpace
  obtain ⟨h, h1, h2⟩ := IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace hc
    (isCoveringMap_proj x₀) he (UniversalCover.basepointLift x₀).2
  exact ⟨⟨h.toEquiv, isometry_of_comp_eq hf (isLocalIsometry_proj x₀).isArcwiseIsometry h2⟩, h1, h2⟩

end UniversalCover

end TopComb.MetricCoverings
