module

public import NonlinearLL.Planner
public import NonlinearLL.Phase
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# The lifted continuity estimate

Outside a window of length `2*w`, the splice equals one of its endpoints.
Inside the window the distance between two unit complex numbers is at most
two. Consequently the error after projection to the circle is at most the
sum of the two endpoint errors plus `4*w`. This proves the lifted condition
without requiring convergence of the real phases.
-/

noncomputable section

open Set MeasureTheory Filter Topology Metric
open scoped Classical

namespace NonlinearLL

private def windowError (c w : ℝ) : ℝ → ℝ :=
  (Icc (c - w) (c + w)).indicator (fun _ => 2)

private theorem windowError_integrable (c w : ℝ) :
    IntervalIntegrable (windowError c w) volume 0 1 := by
  have h : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 1 := intervalIntegrable_const
  exact ⟨h.1.indicator measurableSet_Icc, h.2.indicator measurableSet_Icc⟩

private theorem integral_windowError_le (c : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (∫ x in (0 : ℝ)..1, windowError c w x) ≤ 4 * w := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold windowError
  rw [MeasureTheory.integral_indicator_const (2 : ℝ) measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc, smul_eq_mul]
  calc
    volume.real (Icc (c - w) (c + w) ∩ Ioc 0 1) * 2 ≤
        volume.real (Icc (c - w) (c + w)) * 2 := by
      have hm : volume.real (Icc (c - w) (c + w) ∩ Ioc 0 1) ≤
          volume.real (Icc (c - w) (c + w)) :=
        measureReal_mono inter_subset_left (by simp [Real.volume_Icc])
      exact mul_le_mul_of_nonneg_right hm (by norm_num)
    _ = 4 * w := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring

private theorem phase_planner_pointwise {w : ℝ} (hw : 0 < w)
    (g g₀ g₁ : SmoothMono) (hg : g₀ ≤ g₁) (t : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖phase (planner w g₀ g₁ t) x - phase g x‖ ≤
      (‖phase g₀ x - phase g x‖ + ‖phase g₁ x - phase g x‖) +
        windowError (windowCenter w t) w x := by
  by_cases hxw : x ∈ Icc (windowCenter w t - w) (windowCenter w t + w)
  · have hnorm : ‖phase (planner w g₀ g₁ t) x - phase g x‖ ≤ 2 := by
      calc
        _ ≤ ‖phase (planner w g₀ g₁ t) x‖ + ‖phase g x‖ := norm_sub_le _ _
        _ = 2 := by rw [(phase (planner w g₀ g₁ t)).norm_eq_one hx, (phase g).norm_eq_one hx]; norm_num
    simp only [windowError, indicator_of_mem hxw]
    linarith [norm_nonneg (phase g₀ x - phase g x), norm_nonneg (phase g₁ x - phase g x)]
  · simp only [windowError, indicator_of_notMem hxw, add_zero]
    have heq := planner_eq_splice hw hg t hx
    rw [phase_apply, heq]
    have hout : x < windowCenter w t - w ∨ windowCenter w t + w < x := by
      simpa only [mem_Icc, not_and_or, not_le] using hxw
    rcases hout with hleft | hright
    · rw [splice_left hw g₀ g₁ hleft.le]
      change ‖phase g₀ x - phase g x‖ ≤ _
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [splice_right hw g₀ g₁ hright.le]
      change ‖phase g₁ x - phase g x‖ ≤ _
      exact le_add_of_nonneg_left (norm_nonneg _)

/-- The estimate proving the lifted motion-planning condition. -/
theorem dist_phase_planner_le {w : ℝ} (hw : 0 < w)
    (g g₀ g₁ : SmoothMono) (hg : g₀ ≤ g₁) (t : ℝ) :
    dist (phase (planner w g₀ g₁ t)) (phase g) ≤
      dist (phase g₀) (phase g) + dist (phase g₁) (phase g) + 4 * w := by
  have h₀ : IntervalIntegrable (fun x => ‖phase g₀ x - phase g x‖) volume 0 1 :=
    (((phase g₀).continuousOn.sub (phase g).continuousOn).norm).intervalIntegrable_of_Icc zero_le_one
  have h₁ : IntervalIntegrable (fun x => ‖phase g₁ x - phase g x‖) volume 0 1 :=
    (((phase g₁).continuousOn.sub (phase g).continuousOn).norm).intervalIntegrable_of_Icc zero_le_one
  have hs : IntervalIntegrable (fun x => ‖phase (planner w g₀ g₁ t) x - phase g x‖) volume 0 1 :=
    (((phase (planner w g₀ g₁ t)).continuousOn.sub (phase g).continuousOn).norm).intervalIntegrable_of_Icc zero_le_one
  change (∫ x in (0 : ℝ)..1, ‖phase (planner w g₀ g₁ t) x - phase g x‖) ≤ _
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, (‖phase g₀ x - phase g x‖ + ‖phase g₁ x - phase g x‖) +
        windowError (windowCenter w t) w x :=
      intervalIntegral.integral_mono_on zero_le_one hs
        ((h₀.add h₁).add (windowError_integrable _ _))
        (fun x hx => phase_planner_pointwise hw g g₀ g₁ hg t hx)
    _ = dist (phase g₀) (phase g) + dist (phase g₁) (phase g) +
        ∫ x in (0 : ℝ)..1, windowError (windowCenter w t) w x := by
      rw [intervalIntegral.integral_add (h₀.add h₁) (windowError_integrable _ _),
        intervalIntegral.integral_add h₀ h₁]
      rfl
    _ ≤ _ := add_le_add_right (integral_windowError_le _ hw.le) _

/-- The concrete lifted motion planner of Section 4, with exact endpoints. -/
def liftedPlanner : TopComb.MotionPlanning.LiftedMPA phase
    (fun g₀ g₁ : SmoothMono => g₀ ≤ g₁) where
  s := planner
  cont := continuousOn_planner
  start := fun _ _ _ _ _ => planner_start _ _ _
  finish := fun _ _ _ _ _ => planner_finish _ _ _
  lifted := by
    intro g V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨ball (phase g) (ε / 4), ball_mem_nhds _ (by positivity), ε / 8, by positivity, ?_⟩
    intro w g₀ g₁ t hw hwδ hg _ h₀ h₁
    apply hball
    have h₀' := mem_ball.mp h₀
    have h₁' := mem_ball.mp h₁
    rw [mem_ball]
    have h := dist_phase_planner_le hw.1 g g₀ g₁ hg t
    linarith

theorem liftedPlanner_between {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1)
    {g₀ g₁ : SmoothMono} (hg : g₀ ≤ g₁) (t : ℝ) :
    g₀ ≤ liftedPlanner.s w g₀ g₁ t ∧ liftedPlanner.s w g₀ g₁ t ≤ g₁ :=
  planner_between hw.1 hg t

end NonlinearLL
