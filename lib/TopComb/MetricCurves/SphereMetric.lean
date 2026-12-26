module

public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
import TopComb.AlexandrovSpaces.Spheres
import TopComb.LengthStructures.LocalProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-!
# The inner distance of the unit sphere

The infimum of the lengths of the curves in the unit sphere between `x` and `y` is the angle of `x`
and `y` (`intrinsicEDist_sphere`), for an inner product space of dimension at least `2`. In
dimension `1` the sphere has two points and no curve between them.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 2.3.6.
-/

@[expose] public section

open Set Filter TauCeti Metric InnerProductGeometry TopComb.Discontinuity
open scoped Topology ENNReal NNReal

namespace TopComb.MetricCurves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Near each point of the unit sphere the angle is at most `C` times the distance in `E`, for each
`C > 1`. -/
theorem exists_angle_le_mul_dist {C : ℝ} (hC : 1 < C) : ∃ r > 0, ∀ x y : sphere (0 : E) 1,
    dist x y < r → angle (x : E) y ≤ C * dist x y := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  have hinv : C⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC
  refine ⟨min (1 / 2) (1 - C⁻¹), lt_min one_half_pos (sub_pos.2 hinv), fun x y hxy => ?_⟩
  have h0 := angle_nonneg (x : E) y
  rcases h0.eq_or_lt with h | hpos
  · rw [← h]
    exact mul_nonneg hC0.le dist_nonneg
  have h1 := AngSphere.angle_le_mul_chord x y
  have h2 := AngSphere.chord_eq_two_mul_sin x y
  have hd1 : dist x y < 1 / 2 := hxy.trans_le (min_le_left _ _)
  have hd2 : dist x y < 1 - C⁻¹ := hxy.trans_le (min_le_right _ _)
  set θ := angle (x : E) y
  have hθ : θ ≤ 2 * dist x y := h1.trans (by
    gcongr
    linarith [Real.pi_le_four])
  have h3 := Real.sin_gt_sub_cube (x := θ / 2) (by linarith)
  -- The distance is at least `θ (1 - θ ^ 2 / 24)`.
  have h4 : θ * C⁻¹ ≤ dist x y := by
    rw [h2]
    have h5 : θ ^ 2 ≤ θ := by nlinarith
    have h6 : θ ^ 2 / 16 ≤ 1 - C⁻¹ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h6 h0]
  calc θ = C * (θ * C⁻¹) := by rw [mul_comm θ, mul_inv_cancel_left₀ hC0.ne']
    _ ≤ C * dist x y := by gcongr

/-- **The inner distance of the unit sphere is the angular distance** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 2.3.6, for the circle). -/
theorem intrinsicEDist_sphere (h : 1 < Module.rank ℝ E) (x y : sphere (0 : E) 1) :
    intrinsicEDist x y = ENNReal.ofReal (angle (x : E) y) := by
  refine le_antisymm ?_ ?_
  · -- An arc of a great circle.
    have := TopComb.AlexandrovSpaces.isGeodesicSpace_angSphere h
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment
      (AngSphere.ofSphere x) (AngSphere.ofSphere y)
    have h1 : LipschitzWith 1 (AngSphere.toSphere (E := E)) := .of_dist_le_mul fun u v => by
      rw [NNReal.coe_one, one_mul]
      exact AngSphere.chord_le_angle _ _
    have h2 := intrinsicEDist_le_eVariationOn_Icc zero_le_one
      (h1.continuous.comp_continuousOn hγ.continuousOn)
    simp only [Function.comp_apply, hγ.source, hγ.target, AngSphere.toSphere_ofSphere] at h2
    refine h2.trans ((h1.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γ _)).trans ?_)
    rw [hγ.eVariationOn_eq, ENNReal.coe_one, one_mul, edist_dist]
    exact le_rfl
  · -- The angle is locally almost a `1`-Lipschitz function of the point in the sphere.
    rw [intrinsicEDist_eq_iInf_isCurveJoining]
    refine le_iInf₂ fun γ hγ => ?_
    have key (C : ℝ≥0) (hC : 1 < C) :
        ENNReal.ofReal (angle (x : E) y) ≤ C * eVariationOn γ (Icc 0 1) := by
      obtain ⟨r, hr, hr'⟩ := exists_angle_le_mul_dist (E := E) (C := C) (by exact_mod_cast hC)
      have h1 := LengthStructures.edist_le_mul_eVariationOn (f := AngSphere.ofSphere (E := E))
        (C := C) zero_le_one hγ.continuousOn fun t _ => ⟨ball (γ t) (r / 2),
          ball_mem_nhds _ (half_pos hr), .of_dist_le_mul fun u hu v hv => hr' u v ?_⟩
      · rw [hγ.source, hγ.target, edist_dist] at h1
        exact h1
      · have := dist_triangle_right u v (γ t)
        linarith [mem_ball.1 hu, mem_ball.1 hv]
    by_cases hfin : eVariationOn γ (Icc 0 1) = ∞
    · rw [hfin]
      exact le_top
    have hlim : Tendsto (fun C : ℝ≥0 => (C : ℝ≥0∞) * eVariationOn γ (Icc 0 1)) (𝓝[>] 1)
        (𝓝 (((1 : ℝ≥0) : ℝ≥0∞) * eVariationOn γ (Icc 0 1))) :=
      ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_coe.tendsto 1).mono_left nhdsWithin_le_nhds) (.inr hfin)
    rw [ENNReal.coe_one, one_mul] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with C hC using key C hC

end TopComb.MetricCurves
