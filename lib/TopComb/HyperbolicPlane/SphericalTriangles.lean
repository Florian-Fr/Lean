module

public import TopComb.HyperbolicPlane.Area
public import TopComb.Discontinuity.AngularSphere
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The area of spherical triangles

Let `E` be a Euclidean space of dimension `3`. The unit sphere with the angular metric is
`AngSphere E`; the scaled space `ScaledSpace c (AngSphere E)` is the sphere of curvature `1 / c²`.
The area is the two-dimensional Hausdorff measure `μHE[2]`.

For linearly independent unit vectors `u`, `v`, `w` the spherical triangle consists of the unit
vectors `a u + b v + c w` with `a, b, c ≥ 0`. Its angle at `u` is the angle of the projections of
`v` and `w` to the plane orthogonal to `u`.

## Main definitions and results

* `sphericalTriangle`, `sphericalAngle`.
* `cos_dist_eq_of_sphericalAngle`: the law of cosines on the sphere.
* `volume_dihedral_inter_ball`: a dihedral angle `α` cuts the part `α / (2 π)` out of a ball.
* `euclideanHausdorffMeasure_angSphere`: the areas for the angular metric and for the metric of
  `E` agree.
* `euclideanHausdorffMeasure_sphericalTriangle`: the area of a spherical triangle is
  `α + β + γ - π`.
* `gaussBonnet_sphericalTriangle`: `k S = α + β + γ - π` on the sphere of curvature `k = 1 / c²`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Theorem 5.3.32.
-/

@[expose] public section

open Set Filter MeasureTheory Measure Metric Module InnerProductGeometry TopComb.Discontinuity
  TopComb.MetricConvergence TopComb.MetricVolume
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### Sectors in the plane -/

/-- The closed sector of the complex plane between the directions `1` and `e^{iα}`, `0 < α < π`. -/
private def sector (α : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ 0 ≤ z.re * Real.sin α - z.im * Real.cos α}

private theorem isClosed_sector (α : ℝ) : IsClosed (sector α) :=
  (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_const
    (((Complex.continuous_re.mul continuous_const).sub
      (Complex.continuous_im.mul continuous_const))))

private theorem volume_sector_inter {α : ℝ} (h0 : 0 < α) (hπ : α < Real.pi) (r : ℝ) :
    volume (sector α ∩ {z : ℂ | ‖z‖ ^ 2 < r}) =
      ENNReal.ofReal (α / (2 * Real.pi)) * volume {z : ℂ | ‖z‖ ^ 2 < r} := by
  have hD : MeasurableSet {z : ℂ | ‖z‖ ^ 2 < r} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hS := (isClosed_sector α).measurableSet.inter hD
  let g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal s * {s : ℝ | s ^ 2 < r}.indicator 1 s
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.mul (measurable_one.indicator
      (isOpen_lt (by fun_prop) continuous_const).measurableSet)
  have key (T : Set ℂ) (hT : MeasurableSet T) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
      (h : ∀ s : ℝ, 0 < s → ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal s • T.indicator 1 (Complex.polarCoord.symm (s, θ)) = g s * f θ) :
      volume T = (∫⁻ s in Ioi 0, g s) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, f θ := by
    rw [← lintegral_indicator_one hT, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        (g := fun p ↦ g p.1 * f p.2) fun p hp ↦ h p.1 hp.1 p.2 hp.2, Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod_mul hg.aemeasurable hf.aemeasurable]
  have hmem (s θ : ℝ) (hs : 0 < s) :
      Complex.polarCoord.symm (s, θ) ∈ {z : ℂ | ‖z‖ ^ 2 < r} ↔ s ^ 2 < r := by
    rw [mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hs]
  have h1 := key _ hD 1 measurable_one fun s hs θ hθ ↦ by
    by_cases h : s ^ 2 < r
    · simp only [g]
      rw [indicator_of_mem ((hmem s θ hs).2 h), indicator_of_mem (show s ∈ {s | s ^ 2 < r} from h)]
      simp only [Pi.one_apply, smul_eq_mul, mul_one]
    · simp only [g]
      rw [indicator_of_notMem (mt (hmem s θ hs).1 h),
        indicator_of_notMem (show s ∉ {s | s ^ 2 < r} from h), smul_zero, mul_zero, zero_mul]
  have h2 := key _ hS ((Icc 0 α).indicator 1) (measurable_one.indicator measurableSet_Icc)
    fun s hs θ hθ ↦ by
      have h3 : Complex.polarCoord.symm (s, θ) ∈ sector α ↔ θ ∈ Icc 0 α := by
        have h4 : (Complex.polarCoord.symm (s, θ)).im = s * Real.sin θ := by
          rw [Complex.polarCoord_symm_apply]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        have h5 : (Complex.polarCoord.symm (s, θ)).re = s * Real.cos θ := by
          rw [Complex.polarCoord_symm_apply]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        have h6 : s * Real.cos θ * Real.sin α - s * Real.sin θ * Real.cos α =
            s * Real.sin (α - θ) := by
          rw [Real.sin_sub]; ring
        rw [sector, mem_ofPred_eq, h4, h5, h6, mul_nonneg_iff_of_pos_left hs,
          mul_nonneg_iff_of_pos_left hs]
        constructor
        · rintro ⟨h7, h8⟩
          have h9 : 0 ≤ θ := by
            by_contra h
            exact h7.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 h) hθ.1)
          refine ⟨h9, ?_⟩
          by_contra h
          exact h8.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [not_le.1 h])
            (by linarith [hθ.2]))
        · intro h
          exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h.1 hθ.2.le,
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.2]) (by linarith [h.1])⟩
      have h5 (h : Complex.polarCoord.symm (s, θ) ∈ sector α ∩ {z : ℂ | ‖z‖ ^ 2 < r}) :
          θ ∈ Icc 0 α ∧ s ^ 2 < r := ⟨h3.1 h.1, (hmem s θ hs).1 h.2⟩
      by_cases h : s ^ 2 < r
      · by_cases h' : θ ∈ Icc 0 α
        · have h4 : Complex.polarCoord.symm (s, θ) ∈ sector α ∩ {z : ℂ | ‖z‖ ^ 2 < r} :=
            ⟨h3.2 h', (hmem s θ hs).2 h⟩
          simp only [g]
          rw [indicator_of_mem h4, indicator_of_mem h',
            indicator_of_mem (show s ∈ {s | s ^ 2 < r} from h)]
          simp only [Pi.one_apply, mul_one, smul_eq_mul]
        · rw [indicator_of_notMem fun h4 ↦ h' (h5 h4).1, indicator_of_notMem h', smul_zero,
            mul_zero]
      · simp only [g]
        rw [indicator_of_notMem fun h4 ↦ h (h5 h4).2,
          indicator_of_notMem (show s ∉ {s | s ^ 2 < r} from h), smul_zero, mul_zero, zero_mul]
  have h3 : Icc 0 α ⊆ Ioo (-Real.pi) Real.pi := fun θ hθ ↦
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  rw [h1, h2, setLIntegral_indicator measurableSet_Icc, inter_eq_left.2 h3]
  simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, Real.volume_Ioo, one_mul, sub_zero, sub_neg_eq_add]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  norm_num

/-! ### Dihedral angles -/

private theorem volume_sector_prod {α : ℝ} (h0 : 0 < α) (hπ : α < Real.pi) :
    volume {p : WithLp 2 (ℂ × ℝ) | p.fst ∈ sector α ∧ ‖p‖ < 1} =
      ENNReal.ofReal (α / (2 * Real.pi)) * volume (ball (0 : WithLp 2 (ℂ × ℝ)) 1) := by
  have hn (z : ℂ) (t : ℝ) : ‖WithLp.toLp 2 (z, t)‖ < 1 ↔ ‖z‖ ^ 2 < 1 - t ^ 2 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
      lt_sub_iff_add_lt]
    rfl
  have hm : MeasurableSet {p : WithLp 2 (ℂ × ℝ) | p.fst ∈ sector α ∧ ‖p‖ < 1} :=
    (((isClosed_sector α).preimage (by fun_prop)).measurableSet).inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  rw [← (WithLp.volume_preserving_toLp ℂ ℝ).measure_preimage hm.nullMeasurableSet,
    ← (WithLp.volume_preserving_toLp ℂ ℝ).measure_preimage isOpen_ball.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply_symm, Measure.prod_apply_symm,
    ← lintegral_const_mul]
  · refine lintegral_congr fun t ↦ ?_
    rw [← preimage_comp, ← preimage_comp]
    convert volume_sector_inter h0 hπ (1 - t ^ 2) using 2
    · ext z
      exact and_congr_right fun _ ↦ hn z t
    · congr 1
      ext z
      exact mem_ball_zero_iff.trans (hn z t)
  · exact measurable_measure_prodMk_right
      ((WithLp.volume_preserving_toLp ℂ ℝ).measurable isOpen_ball.measurableSet)
  · exact (WithLp.volume_preserving_toLp ℂ ℝ).measurable isOpen_ball.measurableSet
  · exact (WithLp.volume_preserving_toLp ℂ ℝ).measurable hm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projection of `v` to the orthogonal complement of the unit vector `u`. -/
def orthogonalPart (u v : E) : E := v - ⟪u, v⟫ • u

/-- The **angle at `u`** of the triangle with the vertices `u`, `v`, `w` on the unit sphere: the
angle between the projections of `v` and `w` to the plane orthogonal to `u`, which are tangent to
the sides at `u`. -/
def sphericalAngle (u v w : E) : ℝ := angle (orthogonalPart u v) (orthogonalPart u w)

theorem sphericalAngle_comm (u v w : E) : sphericalAngle u v w = sphericalAngle u w v :=
  angle_comm _ _

theorem inner_orthogonalPart {u : E} (hu : ‖u‖ = 1) (v : E) : ⟪u, orthogonalPart u v⟫ = 0 := by
  rw [orthogonalPart, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

private theorem exists_frame {x y : E} (h : LinearIndependent ℝ ![x, y]) :
    ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ x = ‖x‖ • e₁ ∧
      y = ‖y‖ • (Real.cos (angle x y) • e₁ + Real.sin (angle x y) • e₂) ∧
      0 < angle x y ∧ angle x y < Real.pi ∧ ∀ z, ⟪z, x⟫ = 0 → ⟪z, y⟫ = 0 → ⟪z, e₁⟫ = 0 ∧
        ⟪z, e₂⟫ = 0 := by
  have hx : x ≠ 0 := h.ne_zero 0
  have hy : y ≠ 0 := h.ne_zero 1
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hli (a b : ℝ) (hab : a • x + b • y = 0) : b = 0 :=
    (LinearIndependent.pair_iff.1 h a b hab).2
  have h0 : angle x y ≠ 0 := by
    intro h1
    obtain ⟨-, r, -, hr⟩ := angle_eq_zero_iff.1 h1
    exact one_ne_zero (hli (-r) 1 (by rw [hr, one_smul, neg_smul, neg_add_cancel]))
  have hπ : angle x y ≠ Real.pi := by
    intro h1
    obtain ⟨-, r, -, hr⟩ := angle_eq_pi_iff.1 h1
    exact one_ne_zero (hli (-r) 1 (by rw [hr, one_smul, neg_smul, neg_add_cancel]))
  have h0' : 0 < angle x y := (angle_nonneg x y).lt_of_ne' h0
  have hπ' : angle x y < Real.pi := (angle_le_pi x y).lt_of_ne hπ
  have hs : 0 < Real.sin (angle x y) := Real.sin_pos_of_pos_of_lt_pi h0' hπ'
  set α := angle x y with hα
  have he : ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫ = Real.cos α := by
    rw [real_inner_smul_left, real_inner_smul_right, ← cos_angle_mul_norm_mul_norm x y, ← hα]
    field_simp
  have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx']
  have h2 : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy']
  have h11 : ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  refine ⟨‖x‖⁻¹ • x, (Real.sin α)⁻¹ • (‖y‖⁻¹ • y - Real.cos α • ‖x‖⁻¹ • x), h1, ?_, ?_, ?_, ?_, h0',
    hπ', fun z hzx hzy ↦ ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_one₀ hs.ne']
    refine ((pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero).1 ?_).symm
    rw [@norm_sub_sq_real, h2, real_inner_smul_right, real_inner_comm, he, norm_smul, h1,
      Real.norm_eq_abs, mul_one, sq_abs]
    linarith [Real.sin_sq_add_cos_sq α]
  · rw [real_inner_smul_right, inner_sub_right, he, real_inner_smul_right, h11, mul_one, sub_self,
      mul_zero]
  · rw [smul_inv_smul₀ hx']
  · rw [smul_inv_smul₀ hs.ne', add_sub_cancel, smul_inv_smul₀ hy']
  · rw [real_inner_smul_right, hzx, mul_zero]
  · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hzy, real_inner_smul_right,
      real_inner_smul_right, hzx]
    ring

/-- The coordinates of a Euclidean space of dimension three in an orthonormal frame. -/
private theorem exists_coordinates [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {e₁ e₂ u : E}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (hu : ‖u‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (h1u : ⟪u, e₁⟫ = 0)
    (h2u : ⟪u, e₂⟫ = 0) :
    ∃ Φ : WithLp 2 (ℂ × ℝ) ≃ₗᵢ[ℝ] E, ∀ p, Φ p = p.fst.re • e₁ + p.fst.im • e₂ + p.snd • u := by
  let L : WithLp 2 (ℂ × ℝ) →ₗ[ℝ] E :=
    { toFun p := p.fst.re • e₁ + p.fst.im • e₂ + p.snd • u
      map_add' p q := by
        simp only [WithLp.add_fst, WithLp.add_snd, Complex.add_re, Complex.add_im]
        module
      map_smul' c p := by
        simp only [WithLp.smul_fst, WithLp.smul_snd, Complex.smul_re, Complex.smul_im,
          smul_eq_mul, RingHom.id_apply]
        module }
  have hL (p : WithLp 2 (ℂ × ℝ)) : ‖L p‖ = ‖p‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    change ‖p.fst.re • e₁ + p.fst.im • e₂ + p.snd • u‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
    have h3 : ⟪e₁, e₁⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
    have h4 : ⟪e₂, e₂⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
    have h5 : ⟪u, u⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h3, h4,
      h5, h12, h1u, h2u, real_inner_comm e₁ e₂, real_inner_comm u e₁, real_inner_comm u e₂]
    ring
  have hfin : finrank ℝ (WithLp 2 (ℂ × ℝ)) = finrank ℝ E := by
    rw [hE, (WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq, finrank_prod,
      Complex.finrank_real_complex, finrank_self]
  exact ⟨LinearIsometry.toLinearIsometryEquiv ⟨L, hL⟩ hfin, fun p ↦ rfl⟩

/-- **The volume of a dihedral angle.** The half-planes through `v` and `w` bounded by the line `ℝu`
enclose with the angle `α` the part `α / (2 π)` of the unit ball. -/
theorem volume_dihedral_inter_ball [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : finrank ℝ E = 3) {u v w : E} (hu : ‖u‖ = 1) (h : LinearIndependent ℝ ![u, v, w]) :
    volume ({x | ∃ a b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ x = a • u + b • v + c • w} ∩ ball 0 1) =
      ENNReal.ofReal (sphericalAngle u v w / (2 * Real.pi)) * volume (ball (0 : E) 1) := by
  have hli (a b c : ℝ) (habc : a • u + b • v + c • w = 0) : b = 0 ∧ c = 0 := by
    have h1 := Fintype.linearIndependent_iff.1 h ![a, b, c] (by
      simpa [Fin.sum_univ_three] using habc)
    exact ⟨h1 1, h1 2⟩
  have hxy : LinearIndependent ℝ ![orthogonalPart u v, orthogonalPart u w] := by
    refine LinearIndependent.pair_iff.2 fun b c hbc ↦ hli (-(b * ⟪u, v⟫ + c * ⟪u, w⟫)) b c ?_
    rw [← hbc, orthogonalPart, orthogonalPart]
    module
  obtain ⟨e₁, e₂, h1, h2, h12, hv, hw, h0, hπ, hz⟩ := exists_frame hxy
  obtain ⟨h1u, h2u⟩ := hz u (inner_orthogonalPart hu v) (inner_orthogonalPart hu w)
  obtain ⟨Φ, hΦ⟩ := exists_coordinates hE h1 h2 hu h12 h1u h2u
  have hp : 0 < ‖orthogonalPart u v‖ := norm_pos_iff.2 (hxy.ne_zero 0)
  have hq : 0 < ‖orthogonalPart u w‖ := norm_pos_iff.2 (hxy.ne_zero 1)
  change 0 < sphericalAngle u v w at h0
  change sphericalAngle u v w < Real.pi at hπ
  change orthogonalPart u w = _ • (Real.cos (sphericalAngle u v w) • e₁ +
    Real.sin (sphericalAngle u v w) • e₂) at hw
  set α := sphericalAngle u v w
  set p := ‖orthogonalPart u v‖
  set q := ‖orthogonalPart u w‖
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hv' : v = ⟪u, v⟫ • u + p • e₁ := by rw [← hv, orthogonalPart, add_sub_cancel]
  have hw' : w = ⟪u, w⟫ • u + q • (Real.cos α • e₁ + Real.sin α • e₂) := by
    rw [← hw, orthogonalPart, add_sub_cancel]
  have hpre : Φ ⁻¹' ({x | ∃ a b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ x = a • u + b • v + c • w} ∩ ball 0 1) =
      {p : WithLp 2 (ℂ × ℝ) | p.fst ∈ sector α ∧ ‖p‖ < 1} := by
    ext x
    rw [mem_preimage, mem_inter_iff, mem_ball_zero_iff, Φ.norm_map]
    refine and_congr_left fun _ ↦ ?_
    constructor
    · rintro ⟨a, b, c, hb, hc, habc⟩
      have h3 : Φ x = Φ (WithLp.toLp 2 (⟨b * p + c * q * Real.cos α, c * q * Real.sin α⟩,
          a + b * ⟪u, v⟫ + c * ⟪u, w⟫)) := by
        rw [habc, hΦ]
        change _ = (b * p + c * q * Real.cos α) • e₁ + (c * q * Real.sin α) • e₂ +
          (a + b * ⟪u, v⟫ + c * ⟪u, w⟫) • u
        nth_rw 1 [hv', hw']
        module
      rw [Φ.injective h3]
      refine ⟨mul_nonneg (mul_nonneg hc hq.le) hs.le, ?_⟩
      change 0 ≤ (b * p + c * q * Real.cos α) * Real.sin α - c * q * Real.sin α * Real.cos α
      have : (b * p + c * q * Real.cos α) * Real.sin α - c * q * Real.sin α * Real.cos α =
        b * p * Real.sin α := by ring
      rw [this]
      positivity
    · rintro ⟨h3, h4⟩
      refine ⟨x.snd - (x.fst.re * Real.sin α - x.fst.im * Real.cos α) / (p * Real.sin α) * ⟪u, v⟫ -
        x.fst.im / (q * Real.sin α) * ⟪u, w⟫,
        (x.fst.re * Real.sin α - x.fst.im * Real.cos α) / (p * Real.sin α),
        x.fst.im / (q * Real.sin α), by positivity, by positivity, ?_⟩
      rw [hΦ]
      nth_rw 2 [hv', hw']
      match_scalars <;> field_simp <;> ring
  have hball : Φ ⁻¹' ball 0 1 = ball 0 1 := by
    ext x
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, Φ.norm_map]
  have hΦm (S : Set E) : volume (Φ ⁻¹' S) = volume S :=
    Φ.measurePreserving.measure_preimage_emb Φ.toHomeomorph.measurableEmbedding S
  rw [← hΦm, hpre, volume_sector_prod h0 hπ, ← hΦm (ball 0 1), hball]

/-! ### The trihedral angle -/

section Trihedral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The set of the vectors `a u + b v + c w` with `a, b, c ≥ 0`. -/
private def trihedral (u v w : E) : Set E :=
  {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ x = a • u + b • v + c • w}

private theorem inclusion_exclusion {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {A B C : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (h1 : ν.real Aᶜ = ν.real A) (h2 : ν.real Bᶜ = ν.real B)
    (h3 : ν.real Cᶜ = ν.real C) (h4 : ν.real (A ∪ B ∪ C)ᶜ = ν.real (A ∩ B ∩ C)) :
    2 * ν.real (A ∩ B ∩ C) + ν.real univ / 2 =
      ν.real (B ∩ C) + ν.real (C ∩ A) + ν.real (A ∩ B) := by
  rw [measureReal_compl hA] at h1
  rw [measureReal_compl hB] at h2
  rw [measureReal_compl hC] at h3
  rw [measureReal_compl ((hA.union hB).union hC)] at h4
  have h5 := measureReal_union_add_inter (μ := ν) (s := A) hB
  have h6 := measureReal_union_add_inter (μ := ν) (s := A ∪ B) hC
  have h7 := measureReal_union_add_inter (μ := ν) (s := A ∩ C) (hB.inter hC)
  rw [union_inter_distrib_right] at h6
  have h8 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by ext; simp only [mem_inter_iff]; tauto
  rw [h8] at h7
  rw [inter_comm C A]
  linarith

private theorem volume_trihedral (hE : finrank ℝ E = 3) {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (h : LinearIndependent ℝ ![u, v, w]) :
    4 * Real.pi * volume.real (trihedral u v w ∩ ball 0 1) =
      volume.real (ball (0 : E) 1) * (sphericalAngle u v w + sphericalAngle v w u +
        sphericalAngle w u v - Real.pi) := by
  let b := basisOfLinearIndependentOfCardEqFinrank h (by rw [Fintype.card_fin, hE])
  have hb : ⇑b = ![u, v, w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let f (i : Fin 3) : E →ₗ[ℝ] ℝ := b.coord i
  have hsum (x : E) : x = f 0 x • u + f 1 x • v + f 2 x • w := by
    have h1 := b.sum_repr x
    rw [Fin.sum_univ_three, hb] at h1
    exact h1.symm
  have hf (a₀ a₁ a₂ : ℝ) (i : Fin 3) : f i (a₀ • u + a₁ • v + a₂ • w) = ![a₀, a₁, a₂] i := by
    have h1 : a₀ • u + a₁ • v + a₂ • w = ∑ j, ![a₀, a₁, a₂] j • b j := by
      rw [Fin.sum_univ_three, hb]; rfl
    rw [h1]
    exact congrFun (b.equivFun_symm_apply _ ▸ b.equivFun.apply_symm_apply ![a₀, a₁, a₂]) i
  have hfc (i : Fin 3) : Continuous (f i) := (f i).continuous_of_finiteDimensional
  let A (i : Fin 3) : Set E := {x | 0 ≤ f i x}
  have hA (i : Fin 3) : MeasurableSet (A i) :=
    (isClosed_le continuous_const (hfc i)).measurableSet
  let ν : Measure E := volume.restrict (ball 0 1)
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hν (S : Set E) (hS : MeasurableSet S) : ν S = volume (S ∩ ball 0 1) :=
    Measure.restrict_apply hS
  have hneg (S : Set E) (hS : MeasurableSet S) : ν (-S) = ν S := by
    rw [hν _ hS.neg, hν _ hS, ← Measure.measure_neg volume (S ∩ ball 0 1), inter_neg, neg_ball,
      neg_zero]
  have hae (i : Fin 3) : ∀ᵐ x ∂ν, f i x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have h1 : LinearMap.ker (f i) ≠ ⊤ := by
      intro h2
      have h3 : f i (b i) = 0 := LinearMap.mem_ker.1 (h2 ▸ Submodule.mem_top)
      rw [show f i (b i) = 1 by simp [f]] at h3
      exact one_ne_zero h3
    exact measure_mono_null (fun x hx ↦ by simpa using hx) (addHaar_submodule volume _ h1)
  have h1 (i : Fin 3) : ν (A i)ᶜ = ν (A i) := by
    rw [← hneg _ (hA i).compl]
    refine measure_congr ?_
    filter_upwards [hae i] with x hx
    refine ⟨fun h2 ↦ ?_, fun h2 h3 ↦ hx ?_⟩
    · have h3 : ¬0 ≤ f i (-x) := h2
      rw [map_neg] at h3
      change 0 ≤ f i x
      linarith
    · have h4 : 0 ≤ f i (-x) := h3
      have h5 : 0 ≤ f i x := h2
      rw [map_neg] at h4
      linarith
  have h2 : ν (A 0 ∪ A 1 ∪ A 2)ᶜ = ν (A 0 ∩ A 1 ∩ A 2) := by
    rw [← hneg _ (((hA 0).union (hA 1)).union (hA 2)).compl]
    refine measure_congr ?_
    filter_upwards [hae 0, hae 1, hae 2] with x hx0 hx1 hx2
    have h3 : x ∈ -(A 0 ∪ A 1 ∪ A 2)ᶜ ↔ ¬((0 ≤ -f 0 x ∨ 0 ≤ -f 1 x) ∨ 0 ≤ -f 2 x) := by
      rw [← map_neg, ← map_neg, ← map_neg]; rfl
    refine h3.trans ?_
    change _ ↔ (0 ≤ f 0 x ∧ 0 ≤ f 1 x) ∧ 0 ≤ f 2 x
    push Not
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h4, h5⟩, h6⟩
      have := h4.lt_of_ne' hx0
      have := h5.lt_of_ne' hx1
      have := h6.lt_of_ne' hx2
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have h3 := inclusion_exclusion ν (hA 0) (hA 1) (hA 2) (congrArg ENNReal.toReal (h1 0))
    (congrArg ENNReal.toReal (h1 1)) (congrArg ENNReal.toReal (h1 2)) (congrArg ENNReal.toReal h2)
  have hang (x y z : E) : 0 ≤ sphericalAngle x y z / (2 * Real.pi) :=
    div_nonneg (angle_nonneg _ _) (by positivity)
  have hreal {S : Set E} (hS : MeasurableSet S) {T : Set E} (hST : S = T) {t : ℝ} (ht : 0 ≤ t)
      (hT : volume (T ∩ ball 0 1) = ENNReal.ofReal t * volume (ball (0 : E) 1)) :
      ν.real S = t * volume.real (ball (0 : E) 1) := by
    rw [measureReal_def, hν S hS, hST, hT, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
    rfl
  have h4 := hreal ((hA 1).inter (hA 2)) (T := {x | ∃ a b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧
      x = a • u + b • v + c • w}) (by
    ext x
    refine ⟨fun h ↦ ⟨f 0 x, f 1 x, f 2 x, h.1, h.2, hsum x⟩, ?_⟩
    rintro ⟨a, b, c, hb, hc, rfl⟩
    exact ⟨by change 0 ≤ f 1 _; rw [hf]; exact hb, by change 0 ≤ f 2 _; rw [hf]; exact hc⟩)
    (hang u v w) (volume_dihedral_inter_ball hE hu h)
  have h5 := hreal ((hA 2).inter (hA 0)) (T := {x | ∃ a b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧
      x = a • v + b • w + c • u}) (by
    ext x
    refine ⟨fun h ↦ ⟨f 1 x, f 2 x, f 0 x, h.1, h.2, (hsum x).trans (by abel)⟩, ?_⟩
    rintro ⟨a, b, c, hb, hc, rfl⟩
    rw [show a • v + b • w + c • u = c • u + a • v + b • w by abel]
    exact ⟨by change 0 ≤ f 2 _; rw [hf]; exact hb, by change 0 ≤ f 0 _; rw [hf]; exact hc⟩)
    (hang v w u) (volume_dihedral_inter_ball hE hv (h.comp ![1, 2, 0] (by decide) |> fun h ↦ by
      convert h using 1; ext i; fin_cases i <;> rfl))
  have h6 := hreal ((hA 0).inter (hA 1)) (T := {x | ∃ a b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧
      x = a • w + b • u + c • v}) (by
    ext x
    refine ⟨fun h ↦ ⟨f 2 x, f 0 x, f 1 x, h.1, h.2, (hsum x).trans (by abel)⟩, ?_⟩
    rintro ⟨a, b, c, hb, hc, rfl⟩
    rw [show a • w + b • u + c • v = b • u + c • v + a • w by abel]
    exact ⟨by change 0 ≤ f 0 _; rw [hf]; exact hb, by change 0 ≤ f 1 _; rw [hf]; exact hc⟩)
    (hang w u v) (volume_dihedral_inter_ball hE hw (h.comp ![2, 0, 1] (by decide) |> fun h ↦ by
      convert h using 1; ext i; fin_cases i <;> rfl))
  have h7 : trihedral u v w = A 0 ∩ A 1 ∩ A 2 := by
    ext x
    refine ⟨?_, fun h ↦ ⟨f 0 x, f 1 x, f 2 x, h.1.1, h.1.2, h.2, hsum x⟩⟩
    rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    exact ⟨⟨by change 0 ≤ f 0 _; rw [hf]; exact ha, by change 0 ≤ f 1 _; rw [hf]; exact hb⟩,
      by change 0 ≤ f 2 _; rw [hf]; exact hc⟩
  have h8 : volume.real (trihedral u v w ∩ ball 0 1) = ν.real (A 0 ∩ A 1 ∩ A 2) := by
    rw [h7, measureReal_def, measureReal_def, hν _ (((hA 0).inter (hA 1)).inter (hA 2))]
  have h9 : ν.real univ = volume.real (ball (0 : E) 1) := by
    rw [measureReal_def, hν _ MeasurableSet.univ, univ_inter]; rfl
  rw [h4, h5, h6, h9] at h3
  rw [h8]
  have hπ := Real.pi_pos.ne'
  field_simp at h3
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isClosed_trihedral (hE : finrank ℝ E = 3) {u v w : E}
    (h : LinearIndependent ℝ ![u, v, w]) : IsClosed (trihedral u v w) := by
  let b := basisOfLinearIndependentOfCardEqFinrank h (by rw [Fintype.card_fin, hE])
  have hb : ⇑b = ![u, v, w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have h1 : trihedral u v w = ⋂ i, {x | 0 ≤ b.coord i x} := by
    ext x
    rw [mem_iInter, Fin.forall_fin_succ, Fin.forall_fin_two]
    constructor
    · rintro ⟨a₀, a₁, a₂, h0, h1, h2, rfl⟩
      have h3 : a₀ • u + a₁ • v + a₂ • w = ∑ j, ![a₀, a₁, a₂] j • b j := by
        rw [Fin.sum_univ_three, hb]; rfl
      have h4 (i : Fin 3) : b.coord i (a₀ • u + a₁ • v + a₂ • w) = ![a₀, a₁, a₂] i := by
        rw [h3]
        exact congrFun (b.equivFun_symm_apply _ ▸ b.equivFun.apply_symm_apply ![a₀, a₁, a₂]) i
      simp only [mem_ofPred_eq, h4]
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨_, _, _, h0, h1, h2, ?_⟩
      have h1 := b.sum_repr x
      rw [Fin.sum_univ_three, hb] at h1
      exact h1.symm
  rw [h1]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (b.coord i).continuous_of_finiteDimensional

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smul_mem_trihedral {u v w x : E} {t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ trihedral u v w) : t • x ∈ trihedral u v w := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hx
  exact ⟨t * a, t * b, t * c, by positivity, by positivity, by positivity, by module⟩

/-- The area of the part of the unit sphere in a trihedral angle. -/
private theorem area_trihedral (hE : finrank ℝ E = 3) {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (h : LinearIndependent ℝ ![u, v, w]) :
    μHE[2] (trihedral u v w ∩ sphere 0 1) =
      ENNReal.ofReal (sphericalAngle u v w + sphericalAngle v w u + sphericalAngle w u v -
        Real.pi) ∧
      0 ≤ sphericalAngle u v w + sphericalAngle v w u + sphericalAngle w u v - Real.pi := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; norm_num)
  have hK := (isClosed_trihedral hE h).measurableSet
  have h1 : Ioo (0 : ℝ) 1 • ((↑) '' ((↑) ⁻¹' trihedral u v w : Set (sphere (0 : E) 1)) : Set E) =
      (trihedral u v w ∩ ball 0 1) \ {0} := by
    ext x
    constructor
    · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
      have hy1 : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      refine ⟨⟨smul_mem_trihedral ht.1.le hy, ?_⟩, ?_⟩
      · change t • (y : E) ∈ ball 0 1
        rw [mem_ball_zero_iff, norm_smul, hy1, mul_one, Real.norm_of_nonneg ht.1.le]
        exact ht.2
      · exact smul_ne_zero ht.1.ne' (norm_ne_zero_iff.1 (by rw [hy1]; exact one_ne_zero))
    · rintro ⟨⟨hx, hx1⟩, hx0⟩
      have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
      refine ⟨‖x‖, ⟨hx0', mem_ball_zero_iff.1 hx1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_, rfl⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0'.ne']
      · exact smul_mem_trihedral (by positivity) hx
      · exact smul_inv_smul₀ hx0'.ne' x
  have h2 : volume.real (ball (0 : E) 1) = 4 * Real.pi / 3 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by rw [hE])]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [hE]
    norm_num [Nat.doubleFactorial]
    ring
  have h3 := volume_trihedral hE hu hv hw h
  have h4 : 3 * volume.real (trihedral u v w ∩ ball 0 1) = sphericalAngle u v w +
      sphericalAngle v w u + sphericalAngle w u v - Real.pi := by
    rw [h2] at h3
    have := Real.pi_pos
    refine mul_left_cancel₀ (by positivity : (4 * Real.pi / 3) ≠ 0) ?_
    linarith
  have h5 : volume (trihedral u v w ∩ ball 0 1) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have h6 := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
  rw [show finrank ℝ E - 1 = 2 by rw [hE]] at h6
  refine ⟨?_, h4 ▸ by positivity⟩
  rw [← h4, ← Measure.restrict_apply hK, h6,
    Measure.map_apply measurable_subtype_coe hK, Measure.toSphere_apply' _
      (measurable_subtype_coe hK), h1, measure_sdiff_null (measure_singleton 0), hE,
    ENNReal.ofReal_mul (by norm_num), measureReal_def, ENNReal.ofReal_toReal h5]
  norm_num

end Trihedral

/-! ### The angular metric -/

section Angular

/-- The Borel sets of the unit sphere with the angular metric. -/
instance : MeasurableSpace (AngSphere E) := borel _

instance : BorelSpace (AngSphere E) := ⟨rfl⟩

private theorem inner_self_coe (u : AngSphere E) : ⟪(u : E), (u : E)⟫ = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow]

private theorem cos_dist (u v : AngSphere E) : Real.cos (dist u v) = ⟪(u : E), (v : E)⟫ := by
  rw [AngSphere.dist_eq_angle, cos_angle, AngSphere.coe_norm, AngSphere.coe_norm, mul_one, div_one]

private theorem norm_orthogonalPart (u v : AngSphere E) :
    ‖orthogonalPart (u : E) v‖ = Real.sin (dist u v) := by
  have h0 : 0 ≤ Real.sin (dist u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi dist_nonneg (AngSphere.dist_le_pi u v)
  refine (pow_left_inj₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [Real.sin_sq, cos_dist, orthogonalPart, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_coe, real_inner_comm (u : E) (v : E)]
  ring

/-- **The law of cosines on the unit sphere** with the angular metric. -/
theorem cos_dist_eq_of_sphericalAngle (u v w : AngSphere E) :
    Real.cos (dist v w) = Real.cos (dist u v) * Real.cos (dist u w) +
      Real.sin (dist u v) * Real.sin (dist u w) * Real.cos (sphericalAngle (u : E) v w) := by
  rw [cos_dist v w, ← norm_orthogonalPart, ← norm_orthogonalPart, mul_comm, sphericalAngle,
    mul_comm (_ * _), cos_angle_mul_norm_mul_norm, cos_dist, cos_dist, orthogonalPart,
    orthogonalPart]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_coe, real_inner_comm (u : E) (v : E)]
  ring

private theorem exists_angle_le {c : ℝ} (hc : 1 < c) :
    ∃ δ > 0, ∀ x y : AngSphere E, dist x y < δ → dist x y ≤ c * dist (x : E) y := by
  have hc0 : 0 < c := one_pos.trans hc
  have hc1 : 0 < 1 - c⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hc)
  refine ⟨1 - c⁻¹, hc1, fun x y hxy ↦ ?_⟩
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h1 : dist (x : E) y = 2 * Real.sin (dist x y / 2) :=
    AngSphere.chord_eq_two_mul_sin x.toSphere y.toSphere
  have h2 : c⁻¹ > 0 := inv_pos.2 hc0
  set t := dist x y / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by linarith
  have h3 := Real.sin_gt_sub_cube ht0
  have h4 : c⁻¹ * t ≤ Real.sin t := by
    refine le_trans ?_ h3.le
    have h5 : t ^ 2 ≤ 1 - c⁻¹ := by nlinarith
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 h5), pow_pos ht0 3]
  have h6 : t ≤ c * Real.sin t := by
    have := mul_le_mul_of_nonneg_left h4 hc0.le
    rwa [mul_inv_cancel_left₀ hc0.ne'] at this
  rw [h1]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Volumes for the angular metric.** On subsets of the unit sphere the Hausdorff measures of the
angular metric and of the metric of the Euclidean space agree. -/
theorem euclideanHausdorffMeasure_angSphere (d : ℕ) (s : Set (AngSphere E)) :
    μHE[d] s = μHE[d] ((fun x : AngSphere E ↦ (x : E)) '' s) := by
  have hemb : MeasurableEmbedding fun x : AngSphere E ↦ (x : E) :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comp
      AngSphere.homeomorph.measurableEmbedding
  apply le_antisymm
  · have h1 : (μHE[d] : Measure (AngSphere E)) ≤
        (μHE[d] : Measure E).comap fun x : AngSphere E ↦ (x : E) := by
      refine measure_le_of_locally_le_pow d fun c hc p ↦ ?_
      obtain ⟨δ, hδ, h⟩ := exists_angle_le (E := E) (NNReal.one_lt_coe.2 hc)
      refine ⟨ball p (δ / 2), ball_mem_nhds p (half_pos hδ), fun s hs hs' ↦ ?_⟩
      rw [hemb.comap_apply]
      have h2 := euclideanHausdorffMeasure_image_le_image (K := c) (f := id)
        (g := fun x : AngSphere E ↦ (x : E)) (s := s) (fun x hx y hy ↦ by
          have h3 : dist x y < δ := by
            have h4 := dist_triangle_right x y p
            linarith [mem_ball.1 (hs hx), mem_ball.1 (hs hy)]
          rw [id, id, edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul c.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal (h x y h3)) d
      rwa [image_id] at h2
    have h2 := h1 s
    rwa [hemb.comap_apply] at h2
  · have h2 := euclideanHausdorffMeasure_image_le_image (K := 1)
      (f := fun x : AngSphere E ↦ (x : E)) (g := id) (s := s) (fun x _ y _ ↦ by
        rw [id, id, ENNReal.coe_one, one_mul, edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal (AngSphere.chord_le_angle x.toSphere y.toSphere)) d
    rwa [image_id, ENNReal.coe_one, one_pow, one_mul] at h2

/-- The **spherical triangle** with the vertices `u`, `v`, `w`: the unit vectors
`a u + b v + c w` with `a, b, c ≥ 0`. -/
def sphericalTriangle (u v w : AngSphere E) : Set (AngSphere E) :=
  {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ (x : E) = a • (u : E) + b • (v : E) + c • (w : E)}

variable {u v w : AngSphere E}

private theorem area_aux (hE : finrank ℝ E = 3)
    (h : LinearIndependent ℝ ![(u : E), (v : E), (w : E)]) :
    μHE[2] (sphericalTriangle u v w) = ENNReal.ofReal (sphericalAngle (u : E) v w +
      sphericalAngle (v : E) w u + sphericalAngle (w : E) u v - Real.pi) ∧
      0 ≤ sphericalAngle (u : E) v w + sphericalAngle (v : E) w u + sphericalAngle (w : E) u v -
        Real.pi := by
  have h1 : (fun x : AngSphere E ↦ (x : E)) '' sphericalTriangle u v w =
      trihedral (u : E) v w ∩ sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, mem_sphere_zero_iff_norm.2 y.coe_norm⟩
    · rintro ⟨hx, hx1⟩
      exact ⟨AngSphere.ofSphere ⟨x, hx1⟩, hx, rfl⟩
  rw [euclideanHausdorffMeasure_angSphere, h1]
  exact area_trihedral hE u.coe_norm v.coe_norm w.coe_norm h

/-- The sum of the angles of a spherical triangle is at least `π`. -/
theorem pi_le_sphericalAngle_add_add (hE : finrank ℝ E = 3)
    (h : LinearIndependent ℝ ![(u : E), (v : E), (w : E)]) :
    Real.pi ≤ sphericalAngle (u : E) v w + sphericalAngle (v : E) w u +
      sphericalAngle (w : E) u v :=
  sub_nonneg.1 (area_aux hE h).2

/-- **The area of a spherical triangle** on the unit sphere is `α + β + γ - π`. -/
theorem euclideanHausdorffMeasure_sphericalTriangle (hE : finrank ℝ E = 3)
    (h : LinearIndependent ℝ ![(u : E), (v : E), (w : E)]) :
    μHE[2] (sphericalTriangle u v w) = ENNReal.ofReal (sphericalAngle (u : E) v w +
      sphericalAngle (v : E) w u + sphericalAngle (w : E) u v - Real.pi) :=
  (area_aux hE h).1

/-- **The theorem on the area of a triangle, curvature `k = 1 / c²`.** The area `S` and the angles
of a triangle on the sphere of curvature `k` satisfy `k S = α + β + γ - π`. -/
theorem gaussBonnet_sphericalTriangle {c : ℝ} [NeZero c] (hE : finrank ℝ E = 3)
    (h : LinearIndependent ℝ ![(u : E), (v : E), (w : E)]) :
    1 / c ^ 2 * (μHE[2] (toScaled c '' sphericalTriangle u v w)).toReal =
      sphericalAngle (u : E) v w + sphericalAngle (v : E) w u + sphericalAngle (w : E) u v -
        Real.pi := by
  have hc : c ≠ 0 := NeZero.ne c
  rw [euclideanHausdorffMeasure_image_toScaled, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (abs_nonneg c), sq_abs, (area_aux hE h).1,
    ENNReal.toReal_ofReal (area_aux hE h).2]
  field_simp

end Angular

end TopComb.HyperbolicPlane
