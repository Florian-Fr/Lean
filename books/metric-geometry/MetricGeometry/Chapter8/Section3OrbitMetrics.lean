module

public import TopComb.NonpositiveCurvatureGroups.Overview

/-!
# Chapter 8, Section 3: the metric of the fundamental group and the universal covering

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 281: 8.3.13.

The universal covering of `Y` is `UniversalCover y`, the space of homotopy classes of paths that
start at `y`, with the lifted length metric. The fundamental group acts on it by deck
transformations, and `UniversalCover.basepointLift y` is the class of the constant path. Every
simply connected covering space with the lifted metric is isometric to it, by an isometry that
respects the projections (`TopComb.MetricCoverings.exists_isometryEquiv_universalCover`). The length
of an element of the fundamental group is `loopLength` (Definition 8.3.12).
-/

@[expose] public section

open Set TauCeti Topology TopComb.LengthSpaces TopComb.MetricCoverings TopComb.QuasiIsometries
open TopComb.NonpositiveCurvatureGroups

namespace MetricGeometry

variable {Y : Type*} [MetricSpace Y] [IsLengthSpace Y]

omit [IsLengthSpace Y] in
/-- A space in which every point has a neighborhood `U` such that paths in `U` with the same
endpoints are homotopic in `Y`, as in Definition 8.3.12, is semilocally simply connected. For length
spaces this is the condition for the existence of a universal covering. -/
theorem semilocallySimplyConnectedSpace_of_isPathHomotopyTrivial
    (hY : ∀ z : Y, ∃ U ∈ 𝓝 z, IsPathHomotopyTrivial U) : SemilocallySimplyConnectedSpace Y := by
  refine ⟨fun z => semilocallySimplyConnectedAt_iff_paths.2 ?_⟩
  obtain ⟨U, hU, h⟩ := hY z
  obtain ⟨V, hVU, hV, hz⟩ := mem_nhds_iff.1 hU
  exact ⟨V, hV, hz, fun γ γ' h1 h2 =>
    isPathHomotopyTrivial_def.1 h γ γ' (h1.trans hVU) (h2.trans hVU)⟩

/-- **Exercise 8.3.13** (p. 281): the distance of `g₁` and `g₂` in Definition 8.3.12, the length of
`g₁⁻¹ * g₂`, is the distance of the points `g₁ ỹ` and `g₂ ỹ` of the orbit of the point `ỹ` over `y`
in the universal covering. -/
theorem exercise_8_3_13 [SemilocallySimplyConnectedSpace Y] {y : Y}
    (g₁ g₂ : FundamentalGroup Y y) : loopLength (g₁⁻¹ * g₂) =
      edist (g₁ • (UniversalCover.basepointLift y : UniversalCover y))
        (g₂ • (UniversalCover.basepointLift y : UniversalCover y)) :=
  (edist_smul_basepointLift g₁ g₂).symm

/-- **Exercise 8.3.13** (p. 281), for the metric space of Definition 8.3.12. -/
theorem exercise_8_3_13_metricSpace (hY : ∀ z : Y, ∃ U ∈ 𝓝 z, IsPathHomotopyTrivial U) (y : Y) :
    have := semilocallySimplyConnectedSpace_of_isPathHomotopyTrivial hY
    ∀ g₁ g₂ : FundamentalGroup Y y, (loopMetricSpace hY y).dist g₁ g₂ =
      dist (g₁ • (UniversalCover.basepointLift y : UniversalCover y))
        (g₂ • (UniversalCover.basepointLift y : UniversalCover y)) := by
  intro _ g₁ g₂
  exact (congrArg ENNReal.toReal (exercise_8_3_13 g₁ g₂)).trans (dist_edist _ _).symm

end MetricGeometry
