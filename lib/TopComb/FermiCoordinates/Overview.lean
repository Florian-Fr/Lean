module

public import TopComb.FermiCoordinates.CurvatureEvolution
public import TopComb.FermiCoordinates.DistanceToCurve
public import TopComb.FermiCoordinates.Distortion
public import TopComb.FermiCoordinates.EquidistantFamilies
public import TopComb.FermiCoordinates.LocalLength
public import TopComb.FermiCoordinates.NormalExponential
public import TopComb.FermiCoordinates.PlaneCurves
public import TopComb.FermiCoordinates.SpaceForms
public import TopComb.FermiCoordinates.TurningTangents
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.Euclidean

/-!
# Equidistant curves and the local meaning of the Gaussian curvature: overview

Let `γ` be a curve on a surface with a unit normal field `N`. The coordinates
`(ε, t) ↦ exp_{γ(t)} (ε N(t))` are called Fermi coordinates; their coordinate curves are the normal
geodesics and the curves `γ_ε` equidistant to `γ`. The folder describes the equidistant curves by
the curvature of the surface, and it derives the local form of the metric at a point.

## Equidistant curves

* `IsEquidistantFamily I φ D`: the map `φ (ε, t)` has the metric coefficients `E = 1` and `F = 0`.
  `isEquidistantFamily_exponentialVariation`: the normal geodesics of a curve give such a family.
* `familyCurvature I φ (ε, t)`: the geodesic curvature `k` of `γ_ε` at `t` with respect to the
  normal `∂_ε`. It is `-G_ε / (2 G)` (`IsEquidistantFamily.familyCurvature_eq`), and it satisfies
  the Riccati equation `∂_ε k = k² + K` (`IsEquidistantFamily.hasDerivAt_familyCurvature`), where
  `K` is the Gaussian curvature.
* `IsEquidistantFamily.eventually_infDist_eq`,
  `IsEquidistantFamily.eventually_infDist_eq_of_periodic`: for small `ε` the points of `γ_ε` have
  the distance `|ε|` from the curve `γ_0`.
* `IsEquidistantFamily.familyCurvature_eq_div`: the curvature of the equidistant curves in constant
  curvature. `IsEquidistantFamily.familyCurvature_le_of_curvature_le` and
  `IsEquidistantFamily.familyCurvature_le_of_curvature_le'`: comparison of two surfaces.
* `tendsto_familyCurvature_geodesicCircle`: large circles in curvature `-1` have curvature close
  to one.

## Plane curves

* `IsCurveWithNormal.deriv_equidistant_eq_zero_iff`, `IsCurveWithNormal.familyCurvature_eq`: focal
  points and curvature of the equidistants in a Euclidean plane.
* `windingNumber_deriv_eq_jordanSign`: the theorem of turning tangents;
  `integral_norm_deriv_equidistant_leftNormal`: the inner equidistant of a simple closed curve of
  length `ℓ` at the distance `ε` has the length `ℓ - 2 π ε`, as long as `ε k ≤ 1`.

## Exponential coordinates

* `exists_abs_dist_riemannianExp_sub_le`, `exists_abs_dist_riemannianExp_sub_le_max_cube`: the
  exponential map distorts distances by an error of the third order.
* `exists_isometryEquiv_ball_kCone` and its corollaries: a manifold with constant curvature near a
  point is isometric to the model space near this point.

The example at the end treats the circles in the plane.

The main reference is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Section 6.4.
-/

public section

open Filter Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.FermiCoordinates

/-! ### Example: circles in the plane -/

variable {R : ℝ} (c : ℂ)

/-- The circle of radius `R` with the normal field that points to the centre. -/
theorem isCurveWithNormal_circleMap (hR : 0 < R) :
    IsCurveWithNormal (circleMap c R) (fun t ↦ -circleMap 0 1 t) univ where
  isOpen := isOpen_univ
  contDiffOn := (contDiff_circleMap c R).contDiffOn
  deriv_ne_zero _ _ := deriv_circleMap_ne_zero hR.ne'
  contDiffOn_normal := (contDiff_circleMap 0 1).neg.contDiffOn
  norm_normal _ _ := by simp
  inner_normal t _ := by
    have h1 : circleMap 0 R t = R • circleMap 0 1 t := by simp [circleMap_zero]
    rw [deriv_circleMap, h1, Complex.inner]
    simp [Complex.mul_re, Complex.mul_im]
    ring

/-- The equidistant curve of the circle of radius `R` at the distance `ε` on the side of the centre
has the curvature `1 / (R - ε)`. -/
theorem familyCurvature_circleMap (hR : 0 < R) (e t : ℝ) :
    familyCurvature 𝓘(ℝ, ℂ) (fun z : ℝ × ℝ ↦ circleMap c R z.2 + z.1 • -circleMap 0 1 z.2) (e, t) =
      1 / (R - e) := by
  rw [(isCurveWithNormal_circleMap c hR).familyCurvature_eq Complex.finrank_real_complex
    (mem_univ t), geodesicCurvature_circleMap]
  rw [show 1 - e * R⁻¹ = R⁻¹ * (R - e) by field_simp, div_mul_eq_div_div,
    div_self (inv_ne_zero hR.ne')]

/-- The curvature of the equidistant curves of a circle tends to infinity at its centre. -/
theorem tendsto_familyCurvature_circleMap (hR : 0 < R) (t : ℝ) :
    Tendsto (fun e ↦ familyCurvature 𝓘(ℝ, ℂ)
      (fun z : ℝ × ℝ ↦ circleMap c R z.2 + z.1 • -circleMap 0 1 z.2) (e, t)) (𝓝[<] R) atTop := by
  simp only [familyCurvature_circleMap c hR, one_div]
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h1 : Continuous fun e : ℝ ↦ R - e := by fun_prop
    have h2 := h1.tendsto R
    rw [sub_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with e he using sub_pos.2 he

/-- The equidistant curve of the circle of radius `R` at the distance `ε ≤ R` on the side of the
centre has the length `2 π (R - ε)`. -/
theorem integral_norm_deriv_equidistant_circleMap (hR : 0 < R) {e : ℝ} (he : e ≤ R) :
    ∫ t in (0)..(2 * Real.pi), ‖deriv (fun s ↦ circleMap c R s + e • -circleMap 0 1 s) t‖ =
      2 * Real.pi * (R - e) := by
  have h1 (t : ℝ) := (isCurveWithNormal_circleMap c hR).norm_deriv_equidistant
    Complex.finrank_real_complex (mem_univ t) e
  simp only [h1, geodesicCurvature_circleMap, deriv_circleMap, norm_mul,
    norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  rw [abs_of_nonneg (by rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hR]; exact he)]
  field_simp

end TopComb.FermiCoordinates
