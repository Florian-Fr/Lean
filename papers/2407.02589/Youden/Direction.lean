module

public import Youden.Cross
public import Youden.SphereLaw
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # The direction of a Gaussian normal, up to sign

The ordered Gaussian rows are invariant under simultaneous orthogonal transformations. Their
normal changes by the same transformation and a determinant sign. Consequently every
antipodally symmetric event of its direction has normalized surface measure. -/

@[expose] public section

noncomputable section
namespace Youden
open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal

/-- Independent Gaussian rows have a nonzero normal almost surely, including the empty family. -/
theorem ae_cross_ne_zero (d : ℕ) : ∀ᵐ w ∂gaussPts d (d+1), cross w ≠ 0 := by
  filter_upwards [ae_gaussianRows_linearIndependent (k := d) (n := d+1) (by omega)] with w hw
  exact (cross_ne_zero_iff w).2 hw

private theorem direction_isometry {n : ℕ} (e : sphere (0 : Pt n) 1)
    (Q : Pt n ≃ₗᵢ[ℝ] Pt n) {x : Pt n} (hx : x ≠ 0) :
    sphereDirection e (Q x) = Q • sphereDirection e x := by
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_smul_unitSphere]
  rw [coe_sphereDirection_of_ne_zero _ (by simpa using hx), coe_sphereDirection_of_ne_zero _ hx]
  simp [NormedSpace.normalize]

private theorem direction_neg {n : ℕ} (e : sphere (0 : Pt n) 1) {x : Pt n} (hx : x ≠ 0) :
    sphereDirection e (-x) = -sphereDirection e x := by
  apply Subtype.ext
  change (sphereDirection e (-x) : Pt n) = -(sphereDirection e x : Pt n)
  rw [coe_sphereDirection_of_ne_zero _ (neg_ne_zero.mpr hx), coe_sphereDirection_of_ne_zero _ hx,
    NormedSpace.normalize_neg]

/-- The Gaussian normal and normalized surface measure agree on every antipodally symmetric
event. The pole used to define direction at zero may be chosen arbitrarily. -/
theorem measure_crossDirection_even (d : ℕ) (e : sphere (0 : Pt (d+1)) 1)
    {S : Set (sphere (0 : Pt (d+1)) 1)} (hs : MeasurableSet S) (he : ∀ u, -u ∈ S ↔ u ∈ S) :
    gaussPts d (d+1) {w | sphereDirection e (cross w) ∈ S} =
      uniformSphereMeasure (Pt (d+1)) S := by
  let f (w : Fin d → Pt (d+1)) := sphereDirection e (cross w)
  have hf : Measurable f := (measurable_sphereDirection e).comp (continuous_cross d).measurable
  let P := gaussPts d (d+1)
  let μ := P.map f
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P.map f))
  change P (f ⁻¹' S) = _
  rw [← Measure.map_apply hf hs]
  apply measure_eq_uniformSphere_of_rotations d μ hs
  intro Q
  let rotate (w : Fin d → Pt (d+1)) (i : Fin d) := Q (w i)
  have hr : Measurable rotate := Measurable.of_eval fun i => Q.continuous.measurable.comp (measurable_pi_apply i)
  have hmap : P.map rotate = P := map_isometryRows Q
  have hQs : MeasurableSet ((fun u => Q • u) ⁻¹' S) := (measurable_isometry_sphere Q) hs
  change (P.map f) _ = (P.map f) S
  rw [Measure.map_apply hf hQs, Measure.map_apply hf hs]
  calc
    P (f ⁻¹' ((fun u => Q • u) ⁻¹' S)) = P (rotate ⁻¹' (f ⁻¹' S)) := by
      apply measure_congr
      filter_upwards [ae_cross_ne_zero d] with w hw
      change (Q • sphereDirection e (cross w) ∈ S) ↔ sphereDirection e (cross (rotate w)) ∈ S
      rcases cross_isometry_eq_or_neg Q w with h | h
      · rw [show cross (rotate w) = Q (cross w) from h, direction_isometry _ _ hw]
      · rw [show cross (rotate w) = -Q (cross w) from h, direction_neg _ (by simpa using hw),
          direction_isometry _ _ hw, he]
    _ = P (f ⁻¹' S) := by rw [← Measure.map_apply hr (hf hs), hmap]

/-- Gaussian normals and independent standard Gaussian vectors agree on even measurable cones. -/
theorem measure_cross_cone (d : ℕ) {s : Set (Pt (d+1))} (hs : MeasurableSet s)
    (hneg : ∀ x, -x ∈ s ↔ x ∈ s)
    (hscale : ∀ x (r : ℝ), 0 < r → (r • x ∈ s ↔ x ∈ s)) :
    (gaussPts d (d+1)) (cross ⁻¹' s) = stdGaussian (Pt (d+1)) s := by
  let e : sphere (0 : Pt (d+1)) 1 := ⟨EuclideanSpace.single (Fin.last d) 1,
    by simp⟩
  let S : Set (sphere (0 : Pt (d+1)) 1) := Subtype.val ⁻¹' s
  have hS : MeasurableSet S := measurable_subtype_coe hs
  have hdir (x : Pt (d+1)) (hx : x ≠ 0) : x ∈ s ↔ sphereDirection e x ∈ S := by
    have h := hscale (sphereDirection e x : Pt (d+1)) ‖x‖ (norm_pos_iff.mpr hx)
    simpa [S] using h
  have hz : ∀ᵐ x ∂stdGaussian (Pt (d+1)), x ≠ 0 := by
    rw [stdGaussian_eq_withDensity_norm]
    exact (withDensity_absolutelyContinuous _ _).ae_le (volume.ae_ne (0 : Pt (d+1)))
  calc
    _ = gaussPts d (d+1) {w | sphereDirection e (cross w) ∈ S} := by
      apply measure_congr
      filter_upwards [ae_cross_ne_zero d] with w hw using hdir _ hw
    _ = uniformSphereMeasure (Pt (d+1)) S := measure_crossDirection_even d e hS (fun u => hneg u)
    _ = (stdGaussian (Pt (d+1))) (sphereDirection e ⁻¹' S) := by
      rw [← Measure.map_apply (measurable_sphereDirection e) hS, stdGaussian_map_sphereDirection]
    _ = _ := by
      apply measure_congr
      filter_upwards [hz] with x hx using (hdir x hx).symm

end Youden
