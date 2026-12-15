module

public import TopComb.MetricThickening.Barycenter

@[expose] public section

/-!
# Spherical means of finite probability laws on a sphere

The barycenter `Σ λᵢ xᵢ` of a law `Σ λᵢ δ_{xᵢ}` on a unit sphere (`MetricThickening.barycenter`,
the map `f` of Section 5 of arXiv:1706.04876) has norm at most one. If the support has angular
diameter at most `δ ≤ π/2`, its nonzero barycenter normalizes to a point within angle `δ` of every
support point. This is the estimate in Proposition 5.3 of arXiv:1706.04876 used to contract the law
linearly to the Dirac mass at its normalized barycenter.
-/

noncomputable section

open TopComb.Discontinuity Real

namespace TopComb.MetricThickening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {δ : ℝ}

/-- The barycenter of a finite probability law on the unit sphere has norm at most one. -/
theorem norm_barycenter_le (μ : MetricThickening (AngSphere E) δ) : ‖barycenter μ‖ ≤ 1 := by
  unfold barycenter linearExtVec Finsupp.sum
  refine (norm_sum_le _ _).trans ?_
  have h := μ.total
  rw [Finsupp.sum] at h
  refine (Finset.sum_le_sum fun x _ => ?_).trans_eq h
  rw [norm_smul, AngSphere.coe_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (μ.nonneg x)]

/-- The normalized barycenter is within angle `δ ≤ π/2` of every support point of a law of the
thickening at scale `δ`. This is the support estimate of Proposition 5.3 of arXiv:1706.04876. -/
theorem dist_normalize_barycenter_le (μ : MetricThickening (AngSphere E) δ) (hδ : δ ≤ π / 2)
    (hm : barycenter μ ≠ 0) {x : AngSphere E} (hx : x ∈ μ.weights.support) :
    dist x (AngSphere.normalize (barycenter μ) hm) ≤ δ := by
  set m := barycenter μ
  have hδ0 : 0 ≤ δ := dist_nonneg.trans (μ.dist_le x hx x hx)
  have hcos0 : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hδ⟩
  have hmpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hinner : cos δ ≤ inner ℝ (x : E) m := by
    change cos δ ≤ inner ℝ (x : E) (linearExtVec (fun y : AngSphere E => (y : E)) μ)
    rw [inner_linearExtVec]
    change cos δ ≤ μ.toFiniteProbability.linearExt fun y : AngSphere E => inner ℝ (x : E) (y : E)
    calc cos δ = μ.toFiniteProbability.linearExt fun _ => cos δ :=
          (FiniteProbability.linearExt_const _ _).symm
      _ ≤ μ.toFiniteProbability.linearExt fun y : AngSphere E => inner ℝ (x : E) (y : E) := by
        refine FiniteProbability.linearExt_mono _ fun y hy => ?_
        have hxy := μ.dist_le x hx y hy
        rw [AngSphere.dist_eq_angle] at hxy
        have h := cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
          (by linarith [pi_pos]) hxy
        rwa [InnerProductGeometry.cos_angle, AngSphere.coe_norm, AngSphere.coe_norm, mul_one,
          div_one] at h
  have hcos : cos δ ≤ cos (InnerProductGeometry.angle (x : E) m) := by
    rw [InnerProductGeometry.cos_angle, AngSphere.coe_norm, one_mul, le_div_iff₀ hmpos]
    calc cos δ * ‖m‖ ≤ cos δ * 1 := mul_le_mul_of_nonneg_left (norm_barycenter_le μ) hcos0
      _ ≤ inner ℝ (x : E) m := by rw [mul_one]; exact hinner
  rw [AngSphere.dist_eq_angle, AngSphere.coe_normalize,
    InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hmpos)]
  have h := arccos_le_arccos hcos
  rwa [arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _),
    arccos_cos hδ0 (by linarith [pi_pos])] at h

/-- `π/2` is below the regular-simplex angle of a positive-dimensional inner product space. -/
theorem half_pi_lt_arccos_neg_inv_finrank (hdim : 0 < Module.finrank ℝ E) :
    π / 2 < arccos (-1 / (Module.finrank ℝ E : ℝ)) := by
  have hd : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  rw [← arccos_zero]
  refine strictAntiOn_arccos ⟨?_, ?_⟩ ⟨by norm_num, by norm_num⟩ ?_
  · rw [le_div_iff₀ (by linarith)]; linarith
  · exact (div_neg_of_neg_of_pos (by norm_num) (by linarith)).le.trans (by norm_num)
  · exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

end TopComb.MetricThickening
