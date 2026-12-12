module

public import TopComb.MassPartition.Basic
public import TopComb.Gaussian.Quadrant
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Cdf

/-!
# Equipartitions of the standard Gaussian

Two hyperplanes equipartition the standard Gaussian exactly when both pass through the origin
and their normals are orthogonal. The quadrant formula is Sheppard's (`TopComb.Gaussian.Quadrant`).

From the formalization of arXiv:2609.26723 (`papers/2609.26723`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Gaussian

variable {d : ℕ}

/-- For a finite measure, the quarter-mass equation can be checked in `ℝ`. -/
theorem measure_eq_quarter_iff {μ : Measure (E d)} [IsFiniteMeasure μ] (s : Set (E d)) :
    μ s = 1 / 4 ↔ μ.real s = 1 / 4 := by
  constructor
  · intro h
    rw [measureReal_def, h]
    norm_num
  · intro h
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by norm_num)).mp
    simpa [measureReal_def] using h

/-- Every affine hyperplane with a nonzero normal is null for the standard Gaussian. -/
theorem stdGaussian_hyperplane_null {u : E d} (hu : u ≠ 0) (a : ℝ) :
    stdGaussian (E d) {x | inner ℝ u x = a} = 0 := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hset : {x : E d | inner ℝ u x = a} =
      (fun x => inner ℝ e x) ⁻¹' {a / ‖u‖} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, e, real_inner_smul_left]
    rw [show ‖u‖⁻¹ * inner ℝ u x = inner ℝ u x / ‖u‖ by rw [div_eq_mul_inv, mul_comm]]
    exact (div_left_inj₀ hn.ne').symm
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    stdGaussian_map_inner he, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

/-- The unique bisecting hyperplane for a nonzero standard-Gaussian projection goes through zero. -/
theorem stdGaussian_halfspace_eq_half_iff {u : E d} (hu : u ≠ 0) (a : ℝ) :
    (stdGaussian (E d)).real {x | a < inner ℝ u x} = 1 / 2 ↔ a = 0 := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hset : {x : E d | a < inner ℝ u x} =
      (fun x => inner ℝ e x) ⁻¹' Ioi (a / ‖u‖) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, e, real_inner_smul_left]
    rw [show ‖u‖⁻¹ * inner ℝ u x = inner ℝ u x / ‖u‖ by rw [div_eq_mul_inv, mul_comm]]
    exact (div_lt_div_iff_of_pos_right hn).symm
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    stdGaussian_map_inner he, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hzero := TauCeti.Probability.cdf_gaussianReal_self 0 (v := 1) one_ne_zero
  constructor
  · intro h
    have hcdf : cdf (gaussianReal 0 1) (a / ‖u‖) = cdf (gaussianReal 0 1) 0 := by
      linarith
    have hdiv := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective hcdf
    have ha := (div_eq_iff hn.ne').mp hdiv
    simpa using ha
  · rintro rfl
    simp only [zero_div]
    linarith

/-- A centered standard-Gaussian quadrant has mass one quarter exactly when its normals
are orthogonal. -/
theorem stdGaussian_quadrant_eq_quarter_iff {u v : E d} (hu : u ≠ 0) (hv : v ≠ 0) :
    (stdGaussian (E d)).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} = 1 / 4 ↔
      inner ℝ u v = 0 := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e := ‖u‖⁻¹ • u
  let f := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
  have hf : ‖f‖ = 1 := by
    dsimp [f]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hset : {x : E d | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      {x : E d | 0 < inner ℝ e x ∧ 0 < inner ℝ f x} := by
    ext x
    simp only [mem_ofPred_eq, e, f, real_inner_smul_left,
      mul_pos_iff_of_pos_left (inv_pos.mpr hnu), mul_pos_iff_of_pos_left (inv_pos.mpr hnv)]
  rw [hset, measureReal_stdGaussian_quadrant he hf]
  have hi : inner ℝ e f = 0 ↔ inner ℝ u v = 0 := by
    simp [e, f, real_inner_smul_left, real_inner_smul_right, hnu.ne', hnv.ne']
  rw [← hi]
  constructor
  · intro h
    have hdiv : Real.arcsin (inner ℝ e f) / (2 * Real.pi) = 0 := by linarith
    have hzero := (div_eq_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mp hdiv
    exact Real.arcsin_eq_zero_iff.mp (by simpa using hzero)
  · intro h
    rw [h, Real.arcsin_zero, zero_div, add_zero]

/-- The affine equipartition criterion for the standard Gaussian. -/
theorem isEquipartition_stdGaussian_iff {u v : E d} {a b : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsEquipartition (stdGaussian (E d)) u a v b ↔
      a = 0 ∧ b = 0 ∧ inner ℝ u v = 0 := by
  constructor
  · intro h
    have ha : a = 0 := (stdGaussian_halfspace_eq_half_iff hu a).mp
      (h.halfspace_left (stdGaussian_hyperplane_null hv b))
    have hb : b = 0 := (stdGaussian_halfspace_eq_half_iff hv b).mp
      (h.halfspace_right (stdGaussian_hyperplane_null hu a))
    refine ⟨ha, hb, ?_⟩
    apply (stdGaussian_quadrant_eq_quarter_iff hu hv).mp
    apply (measure_eq_quarter_iff _).mp
    simpa [ha, hb] using h 1 1 (by decide) (by decide)
  · rintro ⟨rfl, rfl, horth⟩ s t hs ht
    have hs' : (s : ℝ) ≠ 0 := by cases s <;> norm_num at *
    have ht' : (t : ℝ) ≠ 0 := by cases t <;> norm_num at *
    apply (measure_eq_quarter_iff _).mpr
    have h := (stdGaussian_quadrant_eq_quarter_iff
      (smul_ne_zero hs' hu) (smul_ne_zero ht' hv)).mpr
        (by simp [real_inner_smul_left, real_inner_smul_right, horth])
    simpa only [sub_zero, real_inner_smul_left] using h

end TopComb.MassPartition
