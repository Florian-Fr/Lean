module

public import TopComb.NormalBalls.AngleInequalities
public import TopComb.NormalBalls.BallComplement
public import TopComb.NormalBalls.BoundaryPoints
public import TopComb.NormalBalls.Extension
public import TopComb.NormalBalls.HalfCone
public import TopComb.NormalBalls.ModelPlanes
public import TopComb.NormalBalls.UniversalCovering

/-!
# Normal balls in spaces of curvature bounded above: overview

This module imports the local theory of spaces of curvature bounded above. A **normal ball**
`IsNormalBall κ p r` is a ball of radius less than `π / (2 √κ)` in which triangles satisfy the
comparison with the model plane of curvature `κ`. Most statements hold for the more general normal
regions `IsNormalRegion κ U`: `U` is convex, triangles in `U` satisfy the comparison, and the
diameter is less than `π / √κ`. A normal region is a CAT(`κ`) space
(`IsNormalRegion.isCATSpace`). The class `CurvatureBoundedAbove X` is for spaces in which every
point has a neighbourhood with some upper curvature bound.

* Normal balls: they are convex (`IsNormalBall.isNormalRegion`); on a compact set there is a common
  radius (`exists_forall_isNormalBall`, `convexityRadius_pos_of_isCompact`).
* Shortest paths in a normal region `U`: they are unique
  (`IsNormalRegion.existsUnique_geodesicSegment`) and depend continuously on the end points
  (`IsNormalRegion.continuousOn_geodesicSegment`); balls in `U` of radius at most `π / (2 √κ)` are
  convex (`IsNormalRegion.isGeodConvex_ball`); geodesics in `U` are shortest paths
  (`IsNormalRegion.isShortestOn_of_isLocalGeodesicOn`).
* Topology: normal balls are contractible (`IsNormalBall.contractibleSpace`), the space is locally
  contractible and has a universal covering (`CurvatureBoundedAbove.exists_isCoveringMap`).
* **Rigidity** (`IsNormalRegion.rigidity_tfae_model`): if an angle of a triangle is equal to the
  comparison angle, then the triangle spans a convex set isometric to the full triangle in the model
  plane. For curvature `0` this is `exists_flatTriangle`. A model plane for every `κ` is given by
  `exists_modelPlane`.
* Angle sum, law of cosines and projection inequality for curvature `0`: `AngleInequalities.lean`.
* Extension of geodesics: `IsExtendibleBeyond`, `IsGeodesicallyComplete`,
  `exists_isLocalGeodesicOn_univ`, `exists_forall_isShortestOn_extension`,
  `eventually_contractibleSpace_ball_diff`.
* Examples: the complement of a ball in a Euclidean space of dimension at least `3` is not a space
  of nonpositive curvature (`not_curvatureLE_ballComplement`); the cone of total angle `π`
  (`HalfCone.not_curvatureBoundedAbove`).
* Boundary points of surfaces: `isBoundaryPoint_iff_exists_contractibleSpace_diff`.

The example at the end is the convexity radius of a CAT(1) space, for example of a sphere of
radius `1`. The general theory of upper curvature bounds is in `TopComb.LengthSpaces`. The main
source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.1.
-/

@[expose] public section

open Real Metric TopComb.LengthSpaces

namespace TopComb.NormalBalls

/-- **Example**: the convexity radius for the bound `1` at every point of a CAT(1) space is
`π / 2`. -/
theorem convexityRadius_one {X : Type*} [MetricSpace X] [IsCATSpace 1 X] (p : X) :
    convexityRadius 1 p = ENNReal.ofReal (π / 2) := by
  have h (r : ℝ) (h0 : 0 < r) (hr : r < π / 2) : IsNormalBall 1 p r :=
    ⟨h0, by rwa [sqrt_one, one_mul], IsCATSpace.isCATOn_univ.mono (Set.subset_univ _)⟩
  refine le_antisymm (iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal ?_) ?_
  · have := hr.lt
    rw [sqrt_one, one_mul] at this
    exact this.le
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc |>.imp fun r hr => hr.2
    have h0 : 0 < r := ENNReal.ofReal_pos.1 (bot_le.trans_lt h1)
    have hr := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h2
    exact h1.trans_le (h r h0 hr).le_convexityRadius

end TopComb.NormalBalls
