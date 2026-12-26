module

public import TopComb.TangentCones.ApproximateMidpoints
public import TopComb.TangentCones.ConeBase

/-!
# Tangent cones and spaces of directions for curvature bounded above: overview

The space of directions `SpaceOfDirections p` of a metric space at a point `p` is the completion of
the set of directions of shortest paths from `p`, with the angle as distance. The tangent cone
`TangentCone p` is the Euclidean cone over it.

* **Tangent cones are CAT(0) spaces**, if the curvature is bounded above
  (`isCATZeroSpace_tangentCone`), and **spaces of directions are CAT(1) spaces**
  (`isCATSpace_spaceOfDirections`). In particular the angle is a locally intrinsic metric
  (`isLocallyIntrinsic_spaceOfDirections`). Neither completeness nor compactness is assumed.
* The logarithmic map `logMap p` and its inverse `expMap p U`: Lipschitz estimates with constants
  that tend to `1` (`CurvatureBoundedAbove.exists_lipschitzOnWith_logMap`,
  `CurvatureGE.exists_lipschitzOnWith_expMap`).
* Geodesically complete, locally compact spaces with curvature bounded above: the space of
  directions is compact (`compactSpace_spaceOfDirections`), and **the tangent cone is the
  Gromov-Hausdorff tangent cone** (`isTangentCone_apex`). The local form is `IsRadialBall`.
* The tangent cone determines the space of directions (`pointedIsometric_tangentCone_iff`).
* Upper curvature bounds in terms of approximate midpoints, for length spaces that need not contain
  shortest paths (`curvatureLE_iff_exists_isCATOnApprox`), and in terms of midpoints
  (`isCATOn_of_midpoint`).

The example at the end is a finite-dimensional Euclidean space, which is isometric to its tangent
cone at every point.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Sections 9.1.1
and 9.1.8. Angles and spaces of directions are defined in `TopComb.MetricAngles`, cones in
`TopComb.MetricCones`, and Gromov-Hausdorff tangent cones in `TopComb.PointedConvergence`.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones.KCone
open TopComb.PointedConvergence

namespace TopComb.TangentCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Balls of a finite-dimensional Euclidean space are radial balls. -/
theorem isRadialBall_euclidean (p : E) {R : ℝ} (hR : 0 < R) : IsRadialBall 0 p R where
  nonneg := le_rfl
  pos := hR
  lt := by simp [pi_pos]
  isCATOn := IsCATSpace.isCATOn _
  isCompact := have := FiniteDimensional.proper ℝ E; isCompact_closedBall p R
  exists_isShortestOn x _ hxp := by
    have h0 : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxp)
    refine ⟨fun t => p + t • (‖x - p‖⁻¹ • (x - p)), fun u _ v _ => ?_, by simp, ?_⟩
    · rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ h0, mul_one, Real.norm_eq_abs]
    · simp only
      rw [dist_comm, dist_eq_norm, smul_smul, mul_inv_cancel₀ h0, one_smul, add_sub_cancel]

/-- **Example**: a finite-dimensional Euclidean space is isometric to its tangent cone at every
point. -/
theorem pointedIsometric_tangentCone_euclidean (p : E) :
    PointedIsometric (apex : TangentCone p) (0 : E) := by
  have h := isRadialBall_euclidean p one_pos
  have := h.compactSpace_spaceOfDirections
  have h1 : ProperSpace (TangentCone p) := properSpace_iff.2 inferInstance
  have := FiniteDimensional.proper ℝ E
  exact h.isTangentCone.pointedIsometric (isTangentCone_normedSpace p)

end TopComb.TangentCones
