module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Discontinuity.AngularSphere
public import TopComb.MetricConvergence.ScaledSpace
import TopComb.ModelSpaces.ScaledForms

/-!
# Chapter 5, Section 3: rescaling the Euclidean plane and the sphere

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.3.2, pp. 163–164,
Exercise 5.3.7.

The space `X` with the metric multiplied by `c` is `ScaledSpace c X`. The unit sphere of a Euclidean
space `V` with the angular metric is `TopComb.Discontinuity.AngSphere V`.
-/

public section

open TopComb.Discontinuity TopComb.MetricConvergence

namespace MetricGeometry

/-- **Exercise 5.3.7** (p. 163): the spaces `E_c`, `c > 0`, that is, the plane with the Euclidean
metric multiplied by `c`, are isometric to `E_1 = ℝ²`, and so to each other. An isometry is
`x ↦ c x`. -/
theorem exercise_5_3_7 {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∃ h : ScaledSpace c (EuclideanSpace ℝ (Fin 2)) ≃ᵢ EuclideanSpace ℝ (Fin 2),
        ∀ x, h (toScaled c x) = c • x) ∧
      Nonempty (ScaledSpace c (EuclideanSpace ℝ (Fin 2)) ≃ᵢ
        ScaledSpace d (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨(normedScaled hc.ne').symm, fun _ ↦ rfl⟩,
    ⟨(normedScaled hc.ne').symm.trans (normedScaled hd.ne')⟩⟩

/-- **After Exercise 5.3.7** (p. 163): for the unit sphere the metrics multiplied by different
numbers `c`, `d > 0` are not isometric. -/
theorem sphere_not_isometric_rescaled {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c ≠ d) :
    IsEmpty (ScaledSpace c (AngSphere (EuclideanSpace ℝ (Fin 3))) ≃ᵢ
      ScaledSpace d (AngSphere (EuclideanSpace ℝ (Fin 3)))) := by
  refine ⟨fun e ↦ h ?_⟩
  have h1 := e.diam_univ
  have h2 := TopComb.ModelSpaces.diam_scaled_angSphere (E := EuclideanSpace ℝ (Fin 3)) 1
  rw [Real.sqrt_one, diam_scaledSpace, div_one, div_one, abs_one, one_mul] at h2
  rw [diam_scaledSpace, diam_scaledSpace, h2, abs_of_pos hc, abs_of_pos hd] at h1
  exact mul_right_cancel₀ Real.pi_ne_zero h1

end MetricGeometry
