module

public import NonlinearLL.Spaces
public import NonlinearLL.Splice
public import TopComb.MotionPlanning.Basic
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# The concrete path and its L¹ continuity

The path returns the original representatives at times zero and one. On the
unit interval it is the smooth moving splice at every time. This distinction
is necessary because representatives outside the unit interval are arbitrary.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace NonlinearLL

/-- The path in the space of smooth monotone phases. Values outside the
admissible endpoint relation or positive-width domain are harmless defaults. -/
def planner (w : ℝ) (g₀ g₁ : SmoothMono) (t : ℝ) : SmoothMono :=
  if t = 0 then g₀ else if t = 1 then g₁ else
    if h : 0 < w ∧ g₀ ≤ g₁ then
      ⟨splice w g₀ g₁ t, splice_contDiffOn w t g₀.smooth g₁.smooth,
        splice_monotoneOn h.1 g₀.monotoneOn g₁.monotoneOn h.2 t⟩
    else g₀

@[simp] theorem planner_start (w : ℝ) (g₀ g₁ : SmoothMono) : planner w g₀ g₁ 0 = g₀ := by
  simp [planner]

@[simp] theorem planner_finish (w : ℝ) (g₀ g₁ : SmoothMono) : planner w g₀ g₁ 1 = g₁ := by
  simp [planner]

theorem planner_eq_splice {w : ℝ} (hw : 0 < w) {g₀ g₁ : SmoothMono}
    (hg : g₀ ≤ g₁) (t : ℝ) : EqOn (planner w g₀ g₁ t) (splice w g₀ g₁ t) (Icc 0 1) := by
  intro x hx
  by_cases h₀ : t = 0
  · subst t
    rw [planner_start]
    exact (splice_start hw g₀ g₁ hx.2).symm
  by_cases h₁ : t = 1
  · subst t
    rw [planner_finish]
    exact (splice_finish hw g₀ g₁ hx.1).symm
  simp [planner, h₀, h₁, hw, hg]

theorem planner_between {w : ℝ} (hw : 0 < w) {g₀ g₁ : SmoothMono}
    (hg : g₀ ≤ g₁) (t : ℝ) : g₀ ≤ planner w g₀ g₁ t ∧ planner w g₀ g₁ t ≤ g₁ := by
  constructor <;> intro x hx <;> rw [planner_eq_splice hw hg t hx]
  · exact left_le_splice w g₀ g₁ t x (hg x hx)
  · exact splice_le_right w g₀ g₁ t x (hg x hx)

/-- Pointwise estimate separating variation of the endpoints from variation
of the smooth window. The reference endpoints occur in the last term. -/
theorem splice_norm_sub_le (w v t u x : ℝ) (g₀ g₁ f₀ f₁ : ℝ → ℝ) :
    ‖splice w g₀ g₁ t x - splice v f₀ f₁ u x‖ ≤
      ‖g₀ x - f₀ x‖ + ‖g₁ x - f₁ x‖ +
        ‖windowWeight w t x - windowWeight v u x‖ * (‖f₀ x‖ + ‖f₁ x‖) := by
  let b := windowWeight w t x
  let c := windowWeight v u x
  have hb : 0 ≤ b := windowWeight_nonneg w t x
  have hb' : b ≤ 1 := windowWeight_le_one w t x
  have hid : splice w g₀ g₁ t x - splice v f₀ f₁ u x =
      ((1 - b) * (g₀ x - f₀ x) + b * (g₁ x - f₁ x)) +
        ((c - b) * f₀ x + (b - c) * f₁ x) := by dsimp [splice, b, c]; ring
  rw [hid]
  calc
    _ ≤ (‖(1 - b) * (g₀ x - f₀ x)‖ + ‖b * (g₁ x - f₁ x)‖) +
        (‖(c - b) * f₀ x‖ + ‖(b - c) * f₁ x‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ ‖g₀ x - f₀ x‖ + ‖g₁ x - f₁ x‖ +
        ‖windowWeight w t x - windowWeight v u x‖ * (‖f₀ x‖ + ‖f₁ x‖) := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hb,
        abs_of_nonneg (sub_nonneg.mpr hb'), abs_sub_comm c b]
      change (1 - b) * |g₀ x - f₀ x| + b * |g₁ x - f₁ x| +
        (|b - c| * |f₀ x| + |b - c| * |f₁ x|) ≤ _
      change _ ≤ |g₀ x - f₀ x| + |g₁ x - f₁ x| + |b - c| * (|f₀ x| + |f₁ x|)
      nlinarith [mul_nonneg hb (abs_nonneg (g₀ x - f₀ x)),
        mul_nonneg (sub_nonneg.mpr hb') (abs_nonneg (g₁ x - f₁ x))]

theorem l1Dist_splice_le (w v t u : ℝ) (g₀ g₁ f₀ f₁ : SmoothMono)
    {C : ℝ} (hC : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖windowWeight w t x - windowWeight v u x‖ ≤ C) :
    l1Dist (splice w g₀ g₁ t) (splice v f₀ f₁ u) ≤
      dist g₀ f₀ + dist g₁ f₁ +
        C * ((∫ x in (0 : ℝ)..1, ‖f₀ x‖) + ∫ x in (0 : ℝ)..1, ‖f₁ x‖) := by
  have hA : IntervalIntegrable (fun x => ‖g₀ x - f₀ x‖) volume 0 1 := ((g₀.continuousOn.sub f₀.continuousOn).norm).intervalIntegrable_of_Icc
    (by norm_num : (0 : ℝ) ≤ 1)
  have hB : IntervalIntegrable (fun x => ‖g₁ x - f₁ x‖) volume 0 1 := ((g₁.continuousOn.sub f₁.continuousOn).norm).intervalIntegrable_of_Icc
    (by norm_num : (0 : ℝ) ≤ 1)
  have hF : IntervalIntegrable (fun x => ‖f₀ x‖) volume 0 1 := f₀.continuousOn.norm.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hG : IntervalIntegrable (fun x => ‖f₁ x‖) volume 0 1 := f₁.continuousOn.norm.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hS : IntervalIntegrable (fun x => ‖splice w g₀ g₁ t x - splice v f₀ f₁ u x‖) volume 0 1 := (((splice_contDiffOn w t g₀.smooth g₁.smooth).continuousOn.sub
    (splice_contDiffOn v u f₀.smooth f₁.smooth).continuousOn).norm).intervalIntegrable_of_Icc
      (by norm_num : (0 : ℝ) ≤ 1)
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, (‖g₀ x - f₀ x‖ + ‖g₁ x - f₁ x‖) + C * (‖f₀ x‖ + ‖f₁ x‖) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hS ((hA.add hB).add ((hF.add hG).const_mul C))
      intro x hx
      exact (splice_norm_sub_le w v t u x g₀ g₁ f₀ f₁).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (hC x hx)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))) _)
    _ = _ := by
      rw [intervalIntegral.integral_add (hA.add hB) ((hF.add hG).const_mul C),
        intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hF hG]
      rfl

/-- Width and time parameters for the window, with positive width. -/
abbrev WindowParameters := {w : ℝ // 0 < w} × ℝ

def weightMap (p : WindowParameters) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x => windowWeight p.1.1 p.2 x.1,
    (windowWeight_contDiff p.1.1 p.2).continuous.comp continuous_subtype_val⟩

theorem continuous_weightMap : Continuous weightMap := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : WindowParameters × Icc (0 : ℝ) 1 =>
    transition ((p.2.1 - ((1 + p.1.1.1) - p.1.2 * (1 + 2 * p.1.1.1))) / p.1.1.1))
  apply transition_continuous.comp
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro p
    exact ne_of_gt p.1.1.2

/-- The admissible domain, with the topology inherited from its parameters. -/
abbrev PlannerParameters := {p : ℝ × SmoothMono × SmoothMono × ℝ //
  0 < p.1 ∧ p.2.1 ≤ p.2.2.1}

def plannerMap (p : PlannerParameters) : SmoothMono :=
  planner p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2

def plannerWeight (p : PlannerParameters) : C(Icc (0 : ℝ) 1, ℝ) :=
  weightMap (⟨p.1.1, p.2.1⟩, p.1.2.2.2)

theorem continuous_plannerWeight : Continuous plannerWeight := by
  apply continuous_weightMap.comp
  exact (continuous_fst.comp continuous_subtype_val).subtype_mk (fun p => p.2.1) |>.prodMk
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem dist_plannerMap_le (p q : PlannerParameters) :
    dist (plannerMap p) (plannerMap q) ≤
      dist p.1.2.1 q.1.2.1 + dist p.1.2.2.1 q.1.2.2.1 +
        dist (plannerWeight p) (plannerWeight q) *
          ((∫ x in (0 : ℝ)..1, ‖q.1.2.1 x‖) + ∫ x in (0 : ℝ)..1, ‖q.1.2.2.1 x‖) := by
  change l1Dist (planner _ _ _ _) (planner _ _ _ _) ≤ _
  rw [l1Dist_congr (planner_eq_splice p.2.1 p.2.2 _) (planner_eq_splice q.2.1 q.2.2 _)]
  apply l1Dist_splice_le
  intro x hx
  exact ContinuousMap.dist_apply_le_dist (f := plannerWeight p) (g := plannerWeight q) ⟨x, hx⟩

theorem continuous_plannerMap : Continuous plannerMap := by
  apply continuous_iff_continuousAt.mpr
  intro q
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h₀ : Continuous (fun p : PlannerParameters => dist p.1.2.1 q.1.2.1) := by fun_prop
  have h₁ : Continuous (fun p : PlannerParameters => dist p.1.2.2.1 q.1.2.2.1) := by fun_prop
  have h₂ : Continuous (fun p : PlannerParameters => dist (plannerWeight p) (plannerWeight q)) :=
    continuous_plannerWeight.dist continuous_const
  have hz : Tendsto (fun p : PlannerParameters =>
      dist p.1.2.1 q.1.2.1 + dist p.1.2.2.1 q.1.2.2.1 +
        dist (plannerWeight p) (plannerWeight q) *
          ((∫ x in (0 : ℝ)..1, ‖q.1.2.1 x‖) + ∫ x in (0 : ℝ)..1, ‖q.1.2.2.1 x‖))
      (𝓝 q) (𝓝 0) := by
        simpa only [Pi.add_def, Pi.mul_def, dist_self, zero_mul, zero_add, add_zero] using (((h₀.add h₁).add (h₂.mul (continuous_const (y :=
          ((∫ x in (0 : ℝ)..1, ‖q.1.2.1 x‖) + ∫ x in (0 : ℝ)..1, ‖q.1.2.2.1 x‖))))).continuousAt (x := q)).tendsto
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => dist_plannerMap_le p q) hz

theorem continuousOn_planner : ContinuousOn
    (fun p : ℝ × SmoothMono × SmoothMono × ℝ => planner p.1 p.2.1 p.2.2.1 p.2.2.2)
    (TopComb.MotionPlanning.plannerDomain (fun g₀ g₁ : SmoothMono => g₀ ≤ g₁)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_plannerMap.comp
    (continuous_subtype_val.subtype_mk fun p => ⟨p.2.1.1, p.2.2.1⟩)

end NonlinearLL
