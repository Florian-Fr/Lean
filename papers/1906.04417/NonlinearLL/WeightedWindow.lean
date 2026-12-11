module

public import NonlinearLL.Integrals
public import NonlinearLL.LiftedPlanner

@[expose] public section

/-!
# Weighted control of a smoothing window

The mass of an interval of length `2*w` tends to zero uniformly in its centre
for every L¹ coefficient. The resulting estimate controls the real-part error
of the smoothed phase in Section 5.
-/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace NonlinearLL

/-- The weighted mass of the part of a smoothing window lying in `[0,1]`. -/
def windowMass (f : ℝ → ℂ) (c w : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (Icc (c - w) (c + w)).indicator (fun x => ‖f x‖) x

theorem windowMass_integrable {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    (c w : ℝ) :
    IntervalIntegrable ((Icc (c - w) (c + w)).indicator (fun x => ‖f x‖)) volume 0 1 :=
  ⟨hf.norm.1.indicator measurableSet_Icc, hf.norm.2.indicator measurableSet_Icc⟩

theorem windowMass_nonneg (f : ℝ → ℂ) (c w : ℝ) : 0 ≤ windowMass f c w := by
  apply intervalIntegral.integral_nonneg_of_forall zero_le_one
  intro x
  exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) x

theorem windowMass_le_l1Dist_add {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (c w : ℝ) : windowMass f c w ≤ l1Dist f g + windowMass g c w := by
  unfold windowMass l1Dist
  rw [← intervalIntegral.integral_add (hf.sub hg).norm (windowMass_integrable hg c w)]
  apply intervalIntegral.integral_mono_on zero_le_one (windowMass_integrable hf c w)
    ((hf.sub hg).norm.add (windowMass_integrable hg c w))
  intro x _
  by_cases hx : x ∈ Icc (c - w) (c + w)
  · simp only [indicator_of_mem hx]
    simpa only [sub_add_cancel] using norm_add_le (f x - g x) (g x)
  · simp [indicator_of_notMem hx, norm_nonneg]

theorem windowMass_le_of_bound {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ C)
    (c : ℝ) {w : ℝ} (hw : 0 ≤ w) : windowMass f c w ≤ 2 * C * w := by
  have hconst : IntervalIntegrable ((Icc (c - w) (c + w)).indicator
      (fun _ : ℝ => C)) volume 0 1 :=
    ⟨(intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume 0 1).1.indicator
        measurableSet_Icc,
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume 0 1).2.indicator
        measurableSet_Icc⟩
  calc
    windowMass f c w ≤ ∫ x in (0 : ℝ)..1,
        (Icc (c - w) (c + w)).indicator (fun _ => C) x := by
      apply intervalIntegral.integral_mono_on zero_le_one (windowMass_integrable hf c w) hconst
      intro x hx
      by_cases hxw : x ∈ Icc (c - w) (c + w)
      · simpa only [indicator_of_mem hxw] using hbound x hx
      · simp [indicator_of_notMem hxw]
    _ ≤ 2 * C * w := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_indicator_const C measurableSet_Icc,
        measureReal_restrict_apply measurableSet_Icc, smul_eq_mul]
      calc
        volume.real (Icc (c - w) (c + w) ∩ Ioc 0 1) * C ≤
            volume.real (Icc (c - w) (c + w)) * C :=
          mul_le_mul_of_nonneg_right
            (measureReal_mono inter_subset_left (by simp [Real.volume_Icc])) hC
        _ = 2 * C * w := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring

/-- Absolute continuity of the integral, uniformly over the centre of the window. -/
theorem exists_windowMass_lt {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c w : ℝ, 0 < w → w < δ → windowMass f c w < ε := by
  obtain ⟨g, hg, hfg, C, hC, hbound⟩ := exists_bounded_approx hf (by positivity : 0 < ε / 2)
  refine ⟨ε / (4 * C), by positivity, ?_⟩
  intro c w hw hwδ
  have hm := windowMass_le_l1Dist_add hf hg c w
  have hb := windowMass_le_of_bound hg hC.le (fun x _ => hbound x) c hw.le
  have hcw : 2 * C * w < ε / 2 := by
    have ht := mul_lt_mul_of_pos_left hwδ (by positivity : 0 < 2 * C)
    have heq : 2 * C * (ε / (4 * C)) = ε / 2 := by field_simp; ring
    rwa [heq] at ht
  linarith

/-- A version with a closed upper bound on the width, convenient for capping. -/
theorem exists_windowMass_lt_of_le {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : ℝ, 0 < w → w ≤ δ → ∀ c : ℝ, windowMass f c w < ε := by
  obtain ⟨δ, hδ, hmass⟩ := exists_windowMass_lt hf hε
  refine ⟨δ / 2, by positivity, ?_⟩
  intro w hw hwδ c
  exact hmass c w hw (lt_of_le_of_lt hwδ (by linarith))

/-- Weighted real-part error relative to a scalar target. -/
def realError (f : ℝ → ℂ) (g : SmoothMono) (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ‖f x‖ * |(phase g x).re - a|

theorem realError_integrable {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    (g : SmoothMono) (a : ℝ) :
    IntervalIntegrable (fun x => ‖f x‖ * |(phase g x).re - a|) volume 0 1 := by
  apply hf.norm.mul_continuousOn
  have hc := ((Complex.continuous_re.comp_continuousOn (phase g).continuousOn).sub
    (continuousOn_const (c := a))).norm
  simpa using hc

theorem realError_nonneg (f : ℝ → ℂ) (g : SmoothMono) (a : ℝ) :
    0 ≤ realError f g a :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _))

@[simp] theorem realError_rho (f : ℝ → ℂ) (g : SmoothMono) (a : ℝ) :
    realError f (rho g) (-a) = realError f g a := by
  simp only [realError, phase_rho, SmoothCircleMap.neg_apply, Complex.neg_re,
    neg_sub_neg, abs_sub_comm]

private theorem realError_planner_pointwise {w a : ℝ} (hw : 0 < w) (ha : |a| ≤ 1)
    (f : ℝ → ℂ) (g₀ g₁ : SmoothMono) (hg : g₀ ≤ g₁) (t : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖f x‖ * |(phase (planner w g₀ g₁ t) x).re - a| ≤
      (‖f x‖ * |(phase g₀ x).re - a| + ‖f x‖ * |(phase g₁ x).re - a|) +
        2 * (Icc (windowCenter w t - w) (windowCenter w t + w)).indicator
          (fun x => ‖f x‖) x := by
  by_cases hxw : x ∈ Icc (windowCenter w t - w) (windowCenter w t + w)
  · have hr : |(phase (planner w g₀ g₁ t) x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq ((phase (planner w g₀ g₁ t)).norm_eq_one hx)
    have htwo : |(phase (planner w g₀ g₁ t) x).re - a| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    have hp := mul_le_mul_of_nonneg_left htwo (norm_nonneg (f x))
    simp only [indicator_of_mem hxw]
    nlinarith [mul_nonneg (norm_nonneg (f x)) (abs_nonneg ((phase g₀ x).re - a)),
      mul_nonneg (norm_nonneg (f x)) (abs_nonneg ((phase g₁ x).re - a))]
  · simp only [indicator_of_notMem hxw, mul_zero, add_zero]
    have heq := planner_eq_splice hw hg t hx
    rw [phase_apply, heq]
    have hout : x < windowCenter w t - w ∨ windowCenter w t + w < x := by
      simpa only [mem_Icc, not_and_or, not_le] using hxw
    rcases hout with hl | hr
    · rw [splice_left hw g₀ g₁ hl.le]
      change ‖f x‖ * |(phase g₀ x).re - a| ≤ _
      exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    · rw [splice_right hw g₀ g₁ hr.le]
      change ‖f x‖ * |(phase g₁ x).re - a| ≤ _
      exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (abs_nonneg _))

/-- The weighted splice estimate used to propagate the Section 5 invariant. -/
theorem realError_planner_le {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    {w a : ℝ} (hw : 0 < w) (ha : |a| ≤ 1)
    (g₀ g₁ : SmoothMono) (hg : g₀ ≤ g₁) (t : ℝ) :
    realError f (planner w g₀ g₁ t) a ≤ realError f g₀ a + realError f g₁ a +
      2 * windowMass f (windowCenter w t) w := by
  have h₀ := realError_integrable hf g₀ a
  have h₁ := realError_integrable hf g₁ a
  have hs := realError_integrable hf (planner w g₀ g₁ t) a
  have hm := (windowMass_integrable hf (windowCenter w t) w).const_mul 2
  unfold realError windowMass
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h₀ h₁,
    ← intervalIntegral.integral_add (h₀.add h₁) hm]
  exact intervalIntegral.integral_mono_on zero_le_one hs ((h₀.add h₁).add hm)
    (fun x hx => realError_planner_pointwise hw ha f g₀ g₁ hg t hx)

/-- At a zero of a real-coefficient constraint, the real-part error controls
the target scalar times the coefficient's mean. -/
theorem abs_target_mul_integral_le_realError {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (g : SmoothMono) (a : ℝ)
    (hzero : (∫ x in (0 : ℝ)..1, (f x : ℂ) * phase g x) = 0) :
    |a * (∫ x in (0 : ℝ)..1, f x)| ≤ realError (fun x => (f x : ℂ)) g a := by
  have hfc : IntervalIntegrable (fun x => (f x : ℂ)) volume 0 1 :=
    ⟨hf.1.ofReal, hf.2.ofReal⟩
  have hpi := intervalIntegrable_pairing hfc (phase g)
  have hzeroRe : (∫ x in (0 : ℝ)..1, f x * (phase g x).re) = 0 := by
    have heq := Complex.reCLM.intervalIntegral_comp_comm hpi
    change (∫ x in (0 : ℝ)..1, ((f x : ℂ) * phase g x).re) =
      (∫ x in (0 : ℝ)..1, (f x : ℂ) * phase g x).re at heq
    rw [hzero] at heq
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] using heq
  have hprod : IntervalIntegrable (fun x => f x * (phase g x).re) volume 0 1 := by
    apply hf.mul_continuousOn
    simpa only [uIcc_of_le zero_le_one, Function.comp_def] using
      Complex.continuous_re.comp_continuousOn (phase g).continuousOn
  have hdiff : (∫ x in (0 : ℝ)..1, f x * ((phase g x).re - a)) =
      -(a * (∫ x in (0 : ℝ)..1, f x)) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hprod (hf.mul_const a),
      intervalIntegral.integral_mul_const, hzeroRe]
    ring
  have hb := intervalIntegral.abs_integral_le_integral_abs
    (f := fun x => f x * ((phase g x).re - a)) (μ := volume) zero_le_one
  rw [hdiff, abs_neg] at hb
  simpa only [realError, Complex.norm_real, Real.norm_eq_abs, abs_mul] using hb

end NonlinearLL
