module

public import TopComb.CubeSlicing.GaussianAverages
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Hyperplane sections and averages over parallel sections

Let `K` be a convex set in a Euclidean space `E` and `u` a unit vector. If all averages of the
volumes of the sections of `K` by hyperplanes orthogonal to `u`, taken with heat kernels, are at
most `M`, then every section has volume at most `M`, provided that `K` is not contained in the
hyperplane.

The section at height `t` is compared with the sections near `t` on one side: if `p ∈ K` has height
`q ≠ t`, then the section at height `λ t + (1 - λ) q` contains a translate of the `λ`-fold copy of
the section at height `t`. No continuity of the volume of the sections is used.

## Main result

* `TopComb.CubeSlicing.volume_slice_le_of_forall_heatKernel`
-/

public section

open MeasureTheory Set Real Filter Module
open scoped ENNReal Topology RealInnerProductSpace Pointwise

namespace TopComb.CubeSlicing

/-- Substitution of an affine function of slope `a > 0`. -/
private theorem lintegral_comp_affine {a : ℝ} (ha : 0 < a) (r : ℝ) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ t, F t = ∫⁻ t, ENNReal.ofReal a * F (a * t + r) := by
  have h2 : ∫⁻ t, F (a * t + r) = ∫⁻ t, F (t + r) ∂(volume.map (a * ·)) :=
    (lintegral_map (hF.comp (measurable_add_const r)) (measurable_const_mul a)).symm
  rw [lintegral_const_mul _ (by fun_prop), h2, Real.map_volume_mul_left ha.ne',
    lintegral_smul_measure, lintegral_add_right_eq_self F r, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul ha.le, abs_of_pos (inv_pos.2 ha), mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]

private theorem heatKernel_scale {b : ℝ} (hb : 0 < b) (t : ℝ) :
    √b * heatKernel b (√b * t) = heatKernel 1 t := by
  have h : 0 < √b := sqrt_pos.2 hb
  rw [heatKernel, heatKernel, ← mul_assoc, mul_inv_cancel₀ h.ne', mul_pow, sq_sqrt hb.le]
  simp only [sqrt_one, inv_one]
  congr 2
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_add_smul {u : E} (hu : ‖u‖ = 1) (y : (ℝ ∙ u)ᗮ) (r : ℝ) :
    ⟪u, (y : E) + r • u⟫ = r := by
  rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_eq_add {u : E} (hu : ‖u‖ = 1) (p : E) :
    ∃ y : (ℝ ∙ u)ᗮ, p = (y : E) + ⟪u, p⟫ • u := by
  refine ⟨⟨p - ⟪u, p⟫ • u, ?_⟩, by simp⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu]
  ring

/-- The section at a height between `t` and the height of a point of `K` is at least as large as a
homothetic copy of the section at height `t`. -/
private theorem pow_mul_volume_slice_le {K : Set E} (hK : Convex ℝ K) {u : E} (hu : ‖u‖ = 1)
    {p : E} (hp : p ∈ K) (t : ℝ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ENNReal.ofReal (l ^ finrank ℝ (ℝ ∙ u)ᗮ) * volume {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ K} ≤
      volume {y : (ℝ ∙ u)ᗮ | (y : E) + (l * t + (1 - l) * ⟪u, p⟫) • u ∈ K} := by
  obtain ⟨z, hz⟩ := exists_eq_add hu p
  rw [← abs_of_nonneg (pow_nonneg h0 _), ← Measure.addHaar_smul,
    ← measure_preimage_add_right volume (-((1 - l) • z)) (l • _)]
  refine measure_mono fun y hy ↦ ?_
  obtain ⟨w, hw, hwy⟩ := hy
  have hy' : y = l • w + (1 - l) • z := by
    have : l • w = y + -((1 - l) • z) := hwy
    rw [this, neg_add_cancel_right]
  have h2 := hK hw hp h0 (sub_nonneg.2 h1) (by ring)
  rw [mem_ofPred_eq, hy']
  convert! h2 using 1
  conv_rhs => rw [hz]
  push_cast
  module

/-- Tonelli's theorem for the heat kernel in the direction `u`. -/
private theorem lintegral_heatKernel_eq {K : Set E} (hK : MeasurableSet K) {u : E} (hu : ‖u‖ = 1)
    {b : ℝ} (hb : 0 < b) (s : ℝ) :
    ∫⁻ x in K, ENNReal.ofReal (heatKernel b (⟪u, x⟫ - s)) =
      ∫⁻ r, ENNReal.ofReal (heatKernel 1 r) *
        volume {y : (ℝ ∙ u)ᗮ | (y : E) + (√b * r + s) • u ∈ K} := by
  have hm : MeasurableSet {q : (ℝ ∙ u)ᗮ × ℝ | (q.1 : E) + q.2 • u ∈ K} :=
    (by fun_prop : Measurable fun q : (ℝ ∙ u)ᗮ × ℝ ↦ (q.1 : E) + q.2 • u) hK
  have hf : Measurable fun r : ℝ ↦ volume {y : (ℝ ∙ u)ᗮ | (y : E) + r • u ∈ K} :=
    measurable_measure_prodMk_right hm
  have hg : Measurable fun x : E ↦ ENNReal.ofReal (heatKernel b (⟪u, x⟫ - s)) := by fun_prop
  rw [← lintegral_indicator hK, TauCeti.lintegral_eq_lintegral_lintegral_line u hu
    (hg.indicator hK).aemeasurable, lintegral_lintegral_swap]
  · rw [lintegral_comp_affine (sqrt_pos.2 hb) s (by
      refine Measurable.lintegral_prod_left' (f := fun q : (ℝ ∙ u)ᗮ × ℝ ↦ K.indicator
        (fun x : E ↦ ENNReal.ofReal (heatKernel b (⟪u, x⟫ - s))) ((q.1 : E) + q.2 • u)) ?_
      exact (hg.indicator hK).comp (by fun_prop))]
    refine lintegral_congr fun r ↦ ?_
    have h1 (y : (ℝ ∙ u)ᗮ) : K.indicator (fun x : E ↦ ENNReal.ofReal (heatKernel b (⟪u, x⟫ - s)))
        ((y : E) + (√b * r + s) • u) = {y : (ℝ ∙ u)ᗮ | (y : E) + (√b * r + s) • u ∈ K}.indicator
          (fun _ ↦ ENNReal.ofReal (heatKernel b (√b * r))) y := by
      by_cases h : (y : E) + (√b * r + s) • u ∈ K
      · rw [indicator_of_mem h, indicator_of_mem (by exact h), inner_add_smul hu,
          add_sub_cancel_right]
      · rw [indicator_of_notMem h, indicator_of_notMem (by exact h)]
    have h2 : MeasurableSet {y : (ℝ ∙ u)ᗮ | (y : E) + (√b * r + s) • u ∈ K} :=
      (by fun_prop : Measurable fun y : (ℝ ∙ u)ᗮ ↦ (y : E) + (√b * r + s) • u) hK
    simp only [h1]
    rw [lintegral_indicator_const h2, ← mul_assoc, ← ENNReal.ofReal_mul (sqrt_nonneg b),
      heatKernel_scale hb]
  · exact ((hg.indicator hK).comp (by fun_prop : Measurable fun q : (ℝ ∙ u)ᗮ × ℝ ↦
      (q.1 : E) + q.2 • u)).aemeasurable

/-- **Sections and averages.** Let `K` be a measurable convex set and `u` a unit vector. If the
integral over `K` of every heat kernel in the direction `u` is at most `M`, then every section of
`K` by a hyperplane `⟪u, x⟫ = t` that does not contain `K` has volume at most `M`. -/
theorem volume_slice_le_of_forall_heatKernel {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    {u : E} (hu : ‖u‖ = 1) {M : ℝ≥0∞}
    (hM : ∀ b s : ℝ, 0 < b → ∫⁻ x in K, ENNReal.ofReal (heatKernel b (⟪u, x⟫ - s)) ≤ M)
    {t : ℝ} {p : E} (hp : p ∈ K) (hpt : ⟪u, p⟫ ≠ t) :
    volume {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ K} ≤ M := by
  set d := finrank ℝ (ℝ ∙ u)ᗮ
  set V := volume {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ K} with hV
  set q := ⟪u, p⟫ with hq
  have hm : MeasurableSet {q : (ℝ ∙ u)ᗮ × ℝ | (q.1 : E) + q.2 • u ∈ K} :=
    (by fun_prop : Measurable fun q : (ℝ ∙ u)ᗮ × ℝ ↦ (q.1 : E) + q.2 • u) hKm
  have hf : Measurable fun r : ℝ ↦ volume {y : (ℝ ∙ u)ᗮ | (y : E) + r • u ∈ K} :=
    measurable_measure_prodMk_right hm
  have key (l : ℝ) (h0 : 0 < l) (h1 : l < 1) : ENNReal.ofReal (l ^ d) * V ≤ M := by
    -- the centre of the interval between `t` and `l t + (1 - l) q`
    set m := (1 - l) / 2 with hm'
    have hm0 : 0 < m := by rw [hm']; linarith
    set s := (1 - m) * t + m * q with hs
    have hev (r : ℝ) : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (l ^ d) * V ≤
        volume {y : (ℝ ∙ u)ᗮ | (y : E) + (√(1 / ((k : ℝ) + 1)) * r + s) • u ∈ K} := by
      have hc : Continuous fun b : ℝ ↦ |√b * r / (q - t)| := by fun_prop
      have hc' : Tendsto (fun k : ℕ ↦ |√(1 / ((k : ℝ) + 1)) * r / (q - t)|) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [hc'.eventually (gt_mem_nhds hm0)] with k hk
      set e := √(1 / ((k : ℝ) + 1)) * r / (q - t) with he
      have hqt : q - t ≠ 0 := sub_ne_zero.2 hpt
      have h2 : √(1 / ((k : ℝ) + 1)) * r = e * (q - t) := by rw [he]; field_simp
      rw [abs_lt] at hk
      have h3 := pow_mul_volume_slice_le hK hu hp t (l := 1 - m - e) (by linarith) (by linarith)
      have h4 : √(1 / ((k : ℝ) + 1)) * r + s = (1 - m - e) * t + (1 - (1 - m - e)) * q := by
        rw [h2, hs]
        ring
      rw [h4]
      refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) h3
      exact pow_le_pow_left₀ h0.le (by linarith) _
    calc ENNReal.ofReal (l ^ d) * V
        = ∫⁻ r, ENNReal.ofReal (heatKernel 1 r) * (ENNReal.ofReal (l ^ d) * V) := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_heatKernel one_pos, one_mul]
      _ ≤ ∫⁻ r, liminf (fun k : ℕ ↦ ENNReal.ofReal (heatKernel 1 r) *
            volume {y : (ℝ ∙ u)ᗮ | (y : E) + (√(1 / ((k : ℝ) + 1)) * r + s) • u ∈ K}) atTop :=
          lintegral_mono fun r ↦ le_liminf_of_le (by isBoundedDefault)
            ((hev r).mono fun k hk ↦ mul_le_mul' le_rfl hk)
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ r, ENNReal.ofReal (heatKernel 1 r) *
            volume {y : (ℝ ∙ u)ᗮ | (y : E) + (√(1 / ((k : ℝ) + 1)) * r + s) • u ∈ K}) atTop :=
          lintegral_liminf_le fun k ↦ (by fun_prop : Measurable fun r ↦
            ENNReal.ofReal (heatKernel 1 r)).mul (hf.comp (by fun_prop))
      _ ≤ M := liminf_le_of_le (by isBoundedDefault) fun a ha ↦ by
          obtain ⟨k, hk⟩ := ha.exists
          have hb : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          exact hk.trans ((lintegral_heatKernel_eq hKm hu hb s).ge.trans (hM _ _ hb))
  have hlim : Tendsto (fun l : ℝ ↦ ENNReal.ofReal (l ^ d) * V) (𝓝[<] 1) (𝓝 V) := by
    have h1 : Tendsto (fun l : ℝ ↦ ENNReal.ofReal (l ^ d)) (𝓝[<] 1) (𝓝 1) := by
      have := ENNReal.tendsto_ofReal (((continuous_pow d).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio 1)))
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h1 (.inl one_ne_zero)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with l hl
  exact key l hl.1 hl.2

end TopComb.CubeSlicing
