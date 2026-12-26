module

public import MetricGeometry.Chapter1.Section4LipschitzMaps
public import MetricGeometry.Chapter2.Section7MetricDerivative
import MetricGeometry.Chapter2.Section7Speed

/-!
# Chapter 2, Section 7: the dilatation of a curve at a point

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 2.7.8, p. 58.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace MetricGeometry

/-- The dilatation `dil_t(γ)` of the curve `γ` on `I` at the parameter `t`: the upper limit, for
`ε → 0+`, of the dilatations of the restrictions of `γ` to `[t - ε, t + ε]` (Exercise 2.7.8,
p. 58). -/
noncomputable def curveDilAt {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) (I : Set ℝ) (t : ℝ) :
    ℝ≥0∞ := limsup (fun ε => dil ((Icc (t - ε) (t + ε) ∩ I).domRestrict γ)) (𝓝[>] 0)

section

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {I : Set ℝ} {t : ℝ}

/-- If `γ` is Lipschitz with constant `C` near `t`, then the dilatation at `t` is at most `C`. -/
theorem curveDilAt_le {C : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (h : LipschitzOnWith C γ (Icc (t - ε) (t + ε) ∩ I)) : curveDilAt γ I t ≤ C := by
  rw [curveDilAt]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  refine dil_le (lipschitzOnWith_iff_restrict.1 (h.mono (inter_subset_inter_left _ ?_)))
  exact Icc_subset_Icc (by linarith [hr.2]) (by linarith [hr.2])

/-- If the dilatation at `t` is smaller than `a`, then `γ` is Lipschitz near `t` with a constant
smaller than `a`. -/
theorem exists_of_curveDilAt_lt {a : ℝ≥0∞} (h : curveDilAt γ I t < a) :
    ∃ C : ℝ≥0, C < a ∧ ∃ ε > 0, LipschitzOnWith C γ (Icc (t - ε) (t + ε) ∩ I) := by
  obtain ⟨ε, h1, h2⟩ := ((eventually_lt_of_limsup_lt h).and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hCa⟩ := dil_lt_iff.1 h1
  exact ⟨C, hCa, ε, h2, lipschitzOnWith_iff_restrict.2 hC⟩

end

/-- **Exercise 2.7.8** (1) (p. 58): the dilatation of a curve at `t` is at least its speed, if the
speed exists. The parameter `t` is an accumulation point of the interval `I`. -/
theorem exercise_2_7_8_1 {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {I : Set ℝ} {t v : ℝ}
    (hne : (𝓝[I \ {t}] t).NeBot) (ht : t ∈ I) (h : HasSpeed γ I t v) :
    ENNReal.ofReal v ≤ curveDilAt γ I t := by
  by_contra! hlt
  obtain ⟨C, hC, ε, hε, hLip⟩ := exists_of_curveDilAt_lt hlt
  refine hC.not_ge (ENNReal.ofReal_le_of_le_toReal (le_of_tendsto h ?_))
  have hI : Icc (t - ε) (t + ε) ∈ 𝓝[I \ {t}] t :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hI, self_mem_nhdsWithin] with s hs hsI
  have hst : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hsI.2)
  rw [ENNReal.coe_toReal, div_le_iff₀ hst, ← Real.dist_eq]
  exact hLip.dist_le_mul s ⟨hs, hsI.1⟩ t ⟨⟨by linarith, by linarith⟩, ht⟩

/-- **Exercise 2.7.8** (2) (p. 58): if the speed exists for all parameters and is a continuous
function, then the dilatation at each parameter is the speed. -/
theorem exercise_2_7_8_2 {X : Type*} [MetricSpace X] {γ : ℝ → X} {a b : ℝ} (hab : a < b)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Icc a b)) (h : ∀ t ∈ Icc a b, HasSpeed γ (Icc a b) t (v t))
    {t : ℝ} (ht : t ∈ Icc a b) : curveDilAt γ (Icc a b) t = ENNReal.ofReal (v t) := by
  have hne : (𝓝[Icc a b \ {t}] t).NeBot := by
    refine accPt_principal_iff_nhdsWithin.1 ?_
    exact (isPreconnected_Icc.preperfect_of_nontrivial
      ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩) t ht
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (exercise_2_7_8_1 hne ht (h t ht))
  obtain ⟨C, hvC, hCc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  refine lt_of_le_of_lt ?_ hCc
  have hvC : v t < C := by
    by_contra! hle
    refine hvC.not_ge ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  -- the speed is smaller than `C` near `t`
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hv t ht).eventually_lt_const hvC)
  refine curveDilAt_le (half_pos hε) ?_
  have key {s r : ℝ} (hs : s ∈ Icc (t - ε / 2) (t + ε / 2) ∩ Icc a b)
      (hr : r ∈ Icc (t - ε / 2) (t + ε / 2) ∩ Icc a b) (hsr : s ≤ r) :
      edist (γ s) (γ r) ≤ C * edist s r := by
    have hsub : Icc s r ⊆ Icc a b := Icc_subset_Icc hs.2.1 hr.2.2
    refine (eVariationOn.edist_le γ (left_mem_Icc.2 hsr) (right_mem_Icc.2 hsr)).trans ?_
    rw [exercise_2_7_3 hsr (hv.mono hsub) fun u hu =>
      (h u (hsub hu)).mono_left (nhdsWithin_mono _ (sdiff_subset_sdiff_left hsub)),
      edist_dist, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hsr),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ u in s..r, v u ≤ ∫ _ in s..r, (C : ℝ) := by
      refine intervalIntegral.integral_mono_on hsr
        ((hv.mono hsub).intervalIntegrable_of_Icc hsr) intervalIntegrable_const fun u hu => ?_
      refine (hball ⟨?_, hsub hu⟩ : v u < C).le
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1.1, hr.1.2, hu.1, hu.2]
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
  intro s hs r hr
  rcases le_total s r with hsr | hsr
  · exact key hs hr hsr
  · rw [edist_comm (γ s), edist_comm s]
    exact key hr hs hsr

/-- **Exercise 2.7.8** (3) (p. 58): a Lipschitz curve on `[0, 1]` whose dilatation is `1` at each
parameter and whose length is smaller than `1`. It maps `t` to the measure of `U ∩ [0, t]`, where
`U` is an open dense set of small measure. In particular the length is not the integral of the
dilatation. -/
theorem exercise_2_7_8_3 : ∃ γ : ℝ → ℝ, LipschitzWith 1 γ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, curveDilAt γ (Icc 0 1) t = 1) ∧ eVariationOn γ (Icc 0 1) < 1 ∧
    ∫⁻ t in Icc 0 1, curveDilAt γ (Icc 0 1) t ≠ eVariationOn γ (Icc 0 1) := by
  obtain ⟨U, hQU, hU, hvol⟩ : ∃ U ⊇ range ((↑) : ℚ → ℝ), IsOpen U ∧ volume U < 1 := by
    refine (range ((↑) : ℚ → ℝ)).exists_isOpen_lt_of_lt 1 ?_
    rw [(countable_range _).measure_zero]
    exact one_pos
  have hdense : Dense U := Rat.denseRange_cast.mono hQU
  let f : ℝ → ℝ := U.indicator 1
  have hf0 (s : ℝ) : 0 ≤ f s := indicator_nonneg (fun _ _ => zero_le_one) s
  have hf1 (s : ℝ) : f s ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) s
  have hint (a b : ℝ) : IntervalIntegrable f volume a b := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      ((measurable_one.indicator hU.measurableSet).aestronglyMeasurable)
      (.of_forall fun s => ?_)
    change ‖f s‖ ≤ ‖(1 : ℝ)‖
    rw [Real.norm_of_nonneg (hf0 s), norm_one]
    exact hf1 s
  let γ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hsub (a b : ℝ) : γ b - γ a = ∫ s in a..b, f s :=
    intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)
  have hmono : Monotone γ := fun a b hab => by
    rw [← sub_nonneg, hsub]
    exact intervalIntegral.integral_nonneg hab fun s _ => hf0 s
  have hLip : LipschitzWith 1 γ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, hsub, Real.dist_eq, NNReal.coe_one, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    rw [Real.norm_of_nonneg (hf0 s)]
    exact hf1 s
  have hdil (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : curveDilAt γ (Icc 0 1) t = 1 := by
    refine le_antisymm (curveDilAt_le one_pos hLip.lipschitzOnWith) (not_lt.1 fun hlt => ?_)
    obtain ⟨C, hC, ε, hε, hCLip⟩ := exists_of_curveDilAt_lt hlt
    -- an interval in `U` near `t`
    have hne : (Ioo (max (t - ε) 0) (min (t + ε) 1)).Nonempty := by
      refine nonempty_Ioo.2 (max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)) <;> linarith [ht.1, ht.2]
    obtain ⟨p, hp, hpU⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.inter hU) p ⟨hp, hpU⟩
    have hq (s : ℝ) (hs : s ∈ Icc p (p + δ / 2)) : s ∈ Ioo (max (t - ε) 0) (min (t + ε) 1) ∩ U := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2]
    have hmem (s : ℝ) (hs : s ∈ Icc p (p + δ / 2)) :
        s ∈ Icc (t - ε) (t + ε) ∩ Icc (0 : ℝ) 1 := by
      obtain ⟨⟨h1, h2⟩, -⟩ := hq s hs
      exact ⟨⟨(le_max_left _ _).trans h1.le, h2.le.trans (min_le_left _ _)⟩,
        (le_max_right _ _).trans h1.le, h2.le.trans (min_le_right _ _)⟩
    have hle : p ≤ p + δ / 2 := by linarith
    have h1 := hCLip.dist_le_mul _ (hmem _ (right_mem_Icc.2 hle)) _ (hmem _ (left_mem_Icc.2 hle))
    have h2 : ∫ s in p..(p + δ / 2), f s = δ / 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
      · simp
      · rw [uIcc_of_le hle] at hs
        exact indicator_of_mem (hq s hs).2 _
    rw [Real.dist_eq, hsub, h2, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)] at h1
    have h3 : (C : ℝ) < 1 := by exact_mod_cast hC
    nlinarith
  have hlen : eVariationOn γ (Icc 0 1) < 1 := by
    rw [← univ_inter (Icc (0 : ℝ) 1), (hmono.monotoneOn univ).eVariationOn_eq (mem_univ 0)
      (mem_univ 1), hsub, intervalIntegral.integral_of_le zero_le_one]
    simp only [f]
    rw [integral_indicator_one hU.measurableSet, ofReal_measureReal]
    exact (Measure.restrict_apply_le _ _).trans_lt hvol
  refine ⟨γ, hLip, hdil, hlen, ?_⟩
  rw [setLIntegral_congr_fun measurableSet_Icc hdil, setLIntegral_const, Real.volume_Icc]
  simpa using hlen.ne'

end MetricGeometry
