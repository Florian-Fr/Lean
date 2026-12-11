module

public import NonlinearLL.Spaces
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Continuous integral test maps

For arbitrary L¹ coefficients, integration against a circle-valued function is
uniformly continuous in the L¹ pseudometric. Approximation of the coefficient by
a bounded simple function gives a uniform error independent of the circle map.
-/

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace NonlinearLL

/-- The integral test map associated with an L¹ coefficient. -/
noncomputable def pairing (f : ℝ → ℂ) (h : SmoothCircleMap) : ℂ :=
  ∫ x in (0 : ℝ)..1, f x * h x

theorem intervalIntegrable_pairing {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    (h : SmoothCircleMap) : IntervalIntegrable (fun x => f x * h x) volume 0 1 :=
  hf.mul_continuousOn (by simpa using h.continuousOn)

@[simp] theorem pairing_neg (f : ℝ → ℂ) (h : SmoothCircleMap) :
    pairing f (-h) = -pairing f h := by
  simp [pairing, mul_neg]

theorem pairing_sub_left {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (h : SmoothCircleMap) :
    pairing f h - pairing g h = pairing (f - g) h := by
  simp only [pairing, Pi.sub_apply, sub_mul]
  rw [intervalIntegral.integral_sub (intervalIntegrable_pairing hf h)
    (intervalIntegrable_pairing hg h)]

/-- Changing the coefficient has operator norm at most one on circle-valued maps. -/
theorem dist_pairing_coeff_le {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (h : SmoothCircleMap) :
    dist (pairing f h) (pairing g h) ≤ l1Dist f g := by
  rw [dist_eq_norm, pairing_sub_left hf hg]
  calc
    ‖pairing (f - g) h‖ ≤ ∫ x in (0 : ℝ)..1, ‖(f x - g x) * h x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = l1Dist f g := by
      apply intervalIntegral.integral_congr
      intro x hx
      change ‖(f x - g x) * h x‖ = ‖f x - g x‖
      rw [norm_mul, h.norm_eq_one (by simpa using hx), mul_one]

/-- A bounded coefficient defines an L¹-Lipschitz integral test map. -/
theorem dist_pairing_le_of_bound {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    {C : ℝ} (hC : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ C) (h k : SmoothCircleMap) :
    dist (pairing f h) (pairing f k) ≤ C * dist h k := by
  rw [dist_eq_norm]
  have hdiff : pairing f h - pairing f k = ∫ x in (0 : ℝ)..1, f x * (h x - k x) := by
    simp only [pairing, mul_sub]
    rw [intervalIntegral.integral_sub (intervalIntegrable_pairing hf h)
      (intervalIntegrable_pairing hf k)]
  rw [hdiff]
  have hi := hf.mul_continuousOn (by simpa using h.continuousOn.sub k.continuousOn)
  have hi' : IntervalIntegrable (fun x => C * ‖h x - k x‖) volume 0 1 :=
    ((h.continuousOn.sub k.continuousOn).norm.intervalIntegrable_of_Icc
      (by norm_num : (0 : ℝ) ≤ 1)).const_mul C
  calc
    ‖∫ x in (0 : ℝ)..1, f x * (h x - k x)‖ ≤ ∫ x in (0 : ℝ)..1, ‖f x * (h x - k x)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ x in (0 : ℝ)..1, C * ‖h x - k x‖ := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi.norm hi'
      intro x hx
      change ‖f x * (h x - k x)‖ ≤ C * ‖h x - k x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
    _ = C * dist h k := by
      rw [intervalIntegral.integral_const_mul]
      rfl

/-- A bounded simple coefficient can approximate any L¹ coefficient on `[0,1]`. -/
theorem exists_bounded_approx {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, IntervalIntegrable g volume 0 1 ∧ l1Dist f g < ε ∧
      ∃ C > 0, ∀ x, ‖g x‖ ≤ C := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hfi : Integrable f μ := hf.1
  obtain ⟨g, hg, hgi⟩ := (memLp_one_iff_integrable.mpr hfi).exists_simpleFunc_eLpNorm_sub_lt
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  have hgi' : Integrable g μ := memLp_one_iff_integrable.mp hgi
  have hgint : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hgi'
  refine ⟨g, hgint, ?_, ?_⟩
  · rw [eLpNorm_one_eq_lintegral_eNorm (hfi.aestronglyMeasurable.sub g.aestronglyMeasurable),
      ← ofReal_integral_norm_eq_lintegral_eNorm (hfi.sub hgi')] at hg
    have hg' : (∫ x, ‖f x - g x‖ ∂μ) < ε := by
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hg
    simpa only [l1Dist, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hg'
  · obtain ⟨C, hC, hgC⟩ := g.finite_range.isBounded.exists_pos_norm_le
    exact ⟨C, hC, fun x => hgC (g x) (mem_range_self x)⟩

/-- The arbitrary-L¹ integral test map is uniformly continuous on circle-valued maps. -/
theorem uniformContinuous_pairing {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) :
    UniformContinuous (pairing f) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨g, hg, hfg, C, hC, hgC⟩ := exists_bounded_approx hf (by positivity : 0 < ε / 4)
  refine ⟨ε / (2 * C), by positivity, ?_⟩
  intro h k hhk
  have h₁ := dist_pairing_coeff_le hf hg h
  have h₂ := dist_pairing_le_of_bound hg (fun x _ => hgC x) h k
  have h₃ := dist_pairing_coeff_le hf hg k
  have h₄ := dist_triangle4 (pairing f h) (pairing g h) (pairing g k) (pairing f k)
  rw [dist_comm (pairing g k) (pairing f k)] at h₄
  have hc : C * dist h k < ε / 2 := by
    have := (mul_lt_mul_of_pos_left hhk hC)
    have heq : C * (ε / (2 * C)) = ε / 2 := by field_simp
    rwa [heq] at this
  linarith

theorem continuous_pairing {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) :
    Continuous (pairing f) := (uniformContinuous_pairing hf).continuous

/-- The finite family of integral constraints used in Corollary 1.4. -/
noncomputable def testMap {n : ℕ} (f : Fin n → ℝ → ℂ) (h : SmoothCircleMap) : Fin n → ℂ :=
  fun j => pairing (f j) h

theorem continuous_testMap {n : ℕ} {f : Fin n → ℝ → ℂ}
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) : Continuous (testMap f) :=
  continuous_pi (fun j => continuous_pairing (hf j))

theorem testMap_neg {n : ℕ} (f : Fin n → ℝ → ℂ) (h : SmoothCircleMap) :
    testMap f (-h) = -testMap f h := by
  funext j
  exact pairing_neg (f j) h

end NonlinearLL
