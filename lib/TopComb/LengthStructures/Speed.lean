module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The length of a curve as the integral of its speed

The speed of a curve `γ` in a metric space at the parameter `t` is the limit of
`d(γ(s), γ(t)) / |s - t|` for `s → t`. If the speed exists for all parameters and is continuous,
then the length of the curve is the integral of its speed
(`eVariationOn_eq_integral_of_tendsto_speed`). If a curve in a finite-dimensional normed space is
differentiable for all parameters, then its length is the integral of the norm of the derivative,
with values in `[0, ∞]`; the derivative need not be continuous
(`eVariationOn_eq_lintegral_of_differentiableOn`).

For absolutely continuous curves and the metric derivative, which exists almost everywhere, see
`AbsolutelyContinuousOnInterval.eVariationOn_eq_lintegral_metricDerivative`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercises 2.3.3
  and 2.7.3.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

section Speed

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- A curve whose speed is at most `M` for all parameters in `[a, b]` is Lipschitz with constant `M`
on `[a, b]`. -/
theorem dist_le_mul_of_speed_le {M : ℝ}
    (h : ∀ t ∈ Icc a b, ∀ r > M, ∀ᶠ s in 𝓝[Icc a b \ {t}] t, dist (γ s) (γ t) ≤ r * |s - t|) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) ≤ M * |s - t| := by
  have hcont : ContinuousOn γ (Icc a b) := by
    intro t ht
    refine continuousWithinAt_sdiff_self.1 (tendsto_iff_dist_tendsto_zero.2 ?_)
    have hlim : Tendsto (fun s => (M + 1) * |s - t|) (𝓝[Icc a b \ {t}] t) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => (M + 1) * |s - t|) (𝓝 t) (𝓝 ((M + 1) * |t - t|)) :=
        Continuous.tendsto (by fun_prop) t
      rw [sub_self, abs_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (h t ht (M + 1) (by linarith)) hlim
  suffices key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (γ s) (γ t) ≤ M * |s - t| by
    intro s hs t ht
    rcases le_total s t with hst | hst
    · exact key s hs t ht hst
    · rw [dist_comm, abs_sub_comm]
      exact key t ht s hs hst
  intro s hs t ht hst
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  -- Compare the distance from `γ s` with a linear function of slope `M' > M`.
  have hM' : ∀ M' > M, dist (γ s) (γ t) ≤ M' * (t - s) := by
    intro M' hM
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun u => dist (γ s) (γ u))
      (f' := fun _ => M) (B := fun u => M' * (u - s)) (B' := fun _ => M')
      (continuous_const.dist continuous_id |>.comp_continuousOn (hcont.mono hsub)) ?_ (by simp)
      (by fun_prop) ?_ (fun _ _ _ => hM)
      (right_mem_Icc.2 hst)
    · intro x hx r hr
      obtain ⟨r', hr1, hr2⟩ := exists_between hr
      have hx' : x ∈ Icc a b := hsub ⟨hx.1, hx.2.le⟩
      have h1 : 𝓝[>] x ≤ 𝓝[Icc a b \ {x}] x := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hx.2]
        exact nhdsWithin_mono x fun u hu =>
          ⟨⟨hx'.1.trans hu.1.le, hu.2.le.trans ht.2⟩, hu.1.ne'⟩
      refine Eventually.frequently ?_
      filter_upwards [h1 (h x hx' r' hr1), self_mem_nhdsWithin] with z hz hxz
      have hxz' : 0 < z - x := sub_pos.2 hxz
      rw [slope_def_field, div_lt_iff₀ hxz']
      rw [abs_of_pos hxz'] at hz
      have h2 := dist_triangle (γ s) (γ x) (γ z)
      rw [dist_comm (γ x)] at h2
      nlinarith
    · intro x _
      simpa using (((hasDerivAt_id x).sub_const s).const_mul M').hasDerivWithinAt
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have h0 : 0 < t - s := sub_pos.2 hlt
    have := hM' (c / (t - s)) ((lt_div_iff₀ h0).2 hc)
    rwa [div_mul_cancel₀ _ h0.ne'] at this

/-- **The length is the integral of the speed** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 2.7.3). Suppose that the speed `v t` of the curve `γ` exists for
all `t ∈ [a, b]`, as a limit in `[a, b]`, and is continuous on `[a, b]`. Then the length of `γ` on
`[a, b]` is the integral of `v`. -/
theorem eVariationOn_eq_integral_of_tendsto_speed {v : ℝ → ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b))
    (h : ∀ t ∈ Icc a b,
      Tendsto (fun s => dist (γ s) (γ t) / |s - t|) (𝓝[Icc a b \ {t}] t) (𝓝 (v t))) :
    eVariationOn γ (Icc a b) = ENNReal.ofReal (∫ t in a..b, v t) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [eVariationOn.subsingleton]
  obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image hv)
  have hM (t : ℝ) (ht : t ∈ Icc a b) : v t ≤ M := hM (mem_image_of_mem v ht)
  have hne (t : ℝ) (ht : t ∈ Icc a b) : (𝓝[Icc a b \ {t}] t).NeBot := by
    have h1 : t ∈ closure (Icc a b \ {t}) := by
      rcases ht.1.eq_or_lt with rfl | hat
      · have h2 : Ioo a b ⊆ Icc a b \ {a} := fun u hu => ⟨⟨hu.1.le, hu.2.le⟩, hu.1.ne'⟩
        refine closure_mono h2 ?_
        rw [closure_Ioo hlt.ne]
        exact ht
      · have h2 : Ioo a t ⊆ Icc a b \ {t} := fun u hu =>
          ⟨⟨hu.1.le, hu.2.le.trans ht.2⟩, hu.2.ne⟩
        refine closure_mono h2 ?_
        rw [closure_Ioo hat.ne]
        exact ⟨hat.le, le_rfl⟩
    exact mem_closure_iff_nhdsWithin_neBot.1 h1
  have hv0 (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ v t :=
    have := hne t ht
    ge_of_tendsto' (h t ht) fun s => by positivity
  have hM0 : 0 ≤ M := (hv0 a (left_mem_Icc.2 hab)).trans (hM a (left_mem_Icc.2 hab))
  -- The curve is Lipschitz, hence absolutely continuous.
  have hLip : LipschitzOnWith M.toNNReal γ (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.coe_toNNReal _ hM0, Real.dist_eq]
    refine dist_le_mul_of_speed_le (fun t ht r hr => ?_) s hs t ht
    filter_upwards [(h t ht).eventually_lt_const ((hM t ht).trans_lt hr), self_mem_nhdsWithin]
      with s hs hst
    have h0 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst.2)
    exact ((div_lt_iff₀ h0).1 hs).le
  rw [← uIcc_of_le hab] at hLip
  rw [← uIcc_of_le hab,
    hLip.absolutelyContinuousOnInterval.eVariationOn_eq_lintegral_metricDerivative,
    uIoc_of_le hab, intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal ((hv.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2
        (.of_forall fun t ht => hv0 t (Ioc_subset_Icc_self ht)))]
  refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
  filter_upwards [volume.ae_ne b] with t htb ht
  -- In the interior the speed is the metric derivative.
  have ht' : t ∈ Ioo a b := ⟨ht.1, ht.2.lt_of_ne htb⟩
  refine TauCeti.metricDerivative_eq_of_tendsto ?_
  have h1 : 𝓝[≠] t ≤ 𝓝[Icc a b \ {t}] t := by
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2), self_mem_nhdsWithin]
      with s hs hst using ⟨hs, hst⟩
  refine ((ENNReal.continuous_ofReal.tendsto _).comp
    ((h t ⟨ht'.1.le, ht'.2.le⟩).mono_left h1)).congr'
    ?_
  filter_upwards [self_mem_nhdsWithin] with s hst
  rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (abs_pos.2 (sub_ne_zero.2 hst)), ← edist_dist,
    edist_dist s t, Real.dist_eq]

end Speed

section Differentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {γ : ℝ → E}
  {a b : ℝ}

/-- **The length of a differentiable curve** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 2.3.3). If `γ` is differentiable on `[a, b]`, then its length is the
integral of `‖γ' t‖`, as a value in `[0, ∞]`. The derivative need not be continuous or
integrable. -/
theorem eVariationOn_eq_lintegral_of_differentiableOn (hγ : DifferentiableOn ℝ γ (Icc a b)) :
    eVariationOn γ (Icc a b) = ∫⁻ t in Icc a b, ‖derivWithin γ (Icc a b) t‖ₑ := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty hba.not_ge]
  have hder (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt γ (deriv γ t) t :=
    ((hγ t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hint : ∫⁻ t in Icc a b, ‖derivWithin γ (Icc a b) t‖ₑ = ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ := by
    rw [setLIntegral_congr (Ioc_ae_eq_Icc (a := a) (b := b)).symm]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [volume.ae_ne b] with t htb ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))]
  rw [hint]
  by_cases hfin : ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ = ∞
  · -- A curve of finite length has an integrable derivative.
    rw [hfin]
    by_contra hvar
    have hBV : BoundedVariationOn γ (uIcc a b) := by rwa [uIcc_of_le hab]
    have hV := (variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn
      (left_mem_uIcc (a := a) (b := b))).intervalIntegrable_deriv
    refine (lt_top_iff_ne_top.1 (lt_of_le_of_lt ?_ hV.1.2)) hfin
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
    filter_upwards [hBV.ae_metricDerivative_le_enorm_deriv_variationOnFromTo, volume.ae_ne b]
      with t h1 htb ht
    rw [← (hder t ⟨ht.1, ht.2.lt_of_ne htb⟩).metricDerivative_eq]
    exact h1 (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self ht)
  · -- If the derivative is integrable, then the curve is absolutely continuous.
    have hderint : IntegrableOn (deriv γ) (Ioc a b) :=
      ⟨(stronglyMeasurable_deriv γ).aestronglyMeasurable, lt_top_iff_ne_top.2 hfin⟩
    have hAC : AbsolutelyContinuousOnInterval γ a b := by
      refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
        (m := fun t => ‖deriv γ t‖ₑ) (by rwa [uIoc_of_le hab]) ?_
      have key (s u : ℝ) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u) :
          edist (γ s) (γ u) ≤ ∫⁻ r in uIoc s u, ‖deriv γ r‖ₑ := by
        have hsub : Icc s u ⊆ Icc a b := Icc_subset_Icc hs.1 hu.2
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsu
          (hγ.continuousOn.mono hsub) (fun t ht => hder t ⟨hs.1.trans_lt ht.1, ht.2.trans_le hu.2⟩)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsu).2
            (hderint.mono_set (Ioc_subset_Ioc hs.1 hu.2)))
        rw [edist_comm, eDist_eq_eNorm_sub, ← h1, intervalIntegral.integral_of_le hsu,
          uIoc_of_le hsu]
        exact eNorm_integral_le_lintegral_eNorm _
      intro s hs u hu
      rw [uIcc_of_le hab] at hs hu
      rcases le_total s u with hsu | hsu
      · exact key s u hs hu hsu
      · rw [edist_comm, uIoc_comm]
        exact key u s hu hs hsu
    have h := hAC.eVariationOn_eq_lintegral_enorm_deriv
    rwa [uIcc_of_le hab, uIoc_of_le hab] at h

end Differentiable

end TopComb.LengthStructures
