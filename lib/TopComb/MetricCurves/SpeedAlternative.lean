module

public import TopComb.MetricCurves.NaturalParameter
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.Analysis.ConstantSpeed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Speed, length and distance of short pieces of a rectifiable path

Let `γ` be a path of finite length on `[a, b]`. For almost all `t` there is a number `v ≥ 0` such
that for short intervals `[s, u]` that contain `t` both the length of `γ` on `[s, u]` and the
distance of `γ s` and `γ u` are `v (u - s)` up to a small multiple of `u - s`
(`ae_exists_tendsto_length_div_and_dist_div`). So for almost all `t` either the length is small
compared with `u - s`, or the distance and the length are asymptotically equal
(`ae_tendsto_length_div_or_tendsto_dist_div_length`). In particular a path of finite length, not
necessarily Lipschitz, has a speed at almost all parameters (`ae_exists_tendsto_dist_div`).

The intervals with an end at `t` alone do not suffice for these statements: at a corner the
distances from `γ t` do not control the distance of `γ s` and `γ u` for `s < t < u`.

## Main definitions

* `straddle t`: the filter of the pairs `(s, u) → (t, t)` with `s ≤ t ≤ u` and `s < u`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.7.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Interval

namespace TopComb.MetricCurves

/-! ### Intervals that contain a point -/

/-- The filter of the pairs `(s, u)` with `s ≤ t ≤ u` and `s < u` that tend to `(t, t)`. -/
def straddle (t : ℝ) : Filter (ℝ × ℝ) := 𝓝[{p | p.1 ≤ t ∧ t ≤ p.2 ∧ p.1 < p.2}] (t, t)

theorem eventually_straddle_iff {t : ℝ} {P : ℝ × ℝ → Prop} : (∀ᶠ p in straddle t, P p) ↔
    ∃ δ > 0, ∀ s u, t - δ < s → s ≤ t → t ≤ u → u < t + δ → s < u → P (s, u) := by
  rw [straddle, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine exists_congr fun δ => and_congr_right fun _ => ⟨fun h s u h1 h2 h3 h4 h5 => ?_,
    fun h p hp hp' => ?_⟩
  · refine h ?_ ⟨h2, h3, h5⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hp
    exact h p.1 p.2 (by linarith [hp.1.1]) hp'.1 hp'.2.1 (by linarith [hp.2.2]) hp'.2.2

/-- The intervals `[t, t + ε]`. -/
theorem tendsto_straddle_right (t : ℝ) : Tendsto (fun ε => (t, t + ε)) (𝓝[>] 0) (straddle t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ε => (t, t + ε)) (𝓝 0) (𝓝 (t, t + 0)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ⟨le_rfl, by simpa using hε.le, by simpa using hε⟩

/-- The intervals `[t - ε, t]`. -/
theorem tendsto_straddle_left (t : ℝ) : Tendsto (fun ε => (t - ε, t)) (𝓝[>] 0) (straddle t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ε => (t - ε, t)) (𝓝 0) (𝓝 (t - 0, t)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ⟨by simpa using hε.le, le_rfl, by simpa using hε⟩

instance (t : ℝ) : (straddle t).NeBot := (tendsto_straddle_right t).neBot

/-- **Derivatives by intervals that contain the point.** -/
theorem _root_.HasDerivAt.tendsto_straddle {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    Tendsto (fun p : ℝ × ℝ => (f p.2 - f p.1) / (p.2 - p.1)) (straddle t) (𝓝 f') := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := (hasDerivAt_iff_isLittleO.1 h).def (half_pos hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine eventually_straddle_iff.2 ⟨δ, hδ, fun s u hs hst htu hu hsu => ?_⟩
  have e1 := h2 (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have e2 := h2 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  simp only [smul_eq_mul, Real.norm_eq_abs] at e1 e2
  rw [abs_of_nonpos (sub_nonpos.2 hst)] at e1
  rw [abs_of_nonneg (sub_nonneg.2 htu)] at e2
  have hpos : 0 < u - s := sub_pos.2 hsu
  rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have e3 : |f u - f s - (u - s) * f'| ≤ ε / 2 * (u - s) := by
    rw [abs_le] at e1 e2 ⊢
    constructor <;> nlinarith
  nlinarith

/-! ### Paths parametrized by arc length -/

variable {X : Type*}

/-- **Short chords of a natural parametrization.** For almost all `x` the ratio of the distance of
`σ s` and `σ u` and of `u - s` tends to `1` for short intervals `[s, u]` that contain `x`. -/
theorem ae_tendsto_dist_div_of_hasUnitSpeedOn [PseudoMetricSpace X] {σ : ℝ → X} {a b : ℝ}
    (hσ : HasUnitSpeedOn σ (uIcc a b)) : ∀ᵐ x, x ∈ uIcc a b →
      Tendsto (fun p : ℝ × ℝ => dist (σ p.1) (σ p.2) / (p.2 - p.1)) (straddle x) (𝓝 1) := by
  have hlip : LipschitzOnWith 1 σ (uIcc a b) := HasConstantSpeedOnWith.lipschitzOnWith hσ
  have hac := hlip.absolutelyContinuousOnInterval
  -- A countable dense set `c` in the image, and the derivatives of the distances from its points.
  obtain ⟨c, hc, hσc⟩ := (isCompact_uIcc.image_of_continuousOn hlip.continuousOn).isSeparable
  have : Countable c := hc.to_subtype
  let m : ℝ → ℝ≥0∞ := fun r => ⨆ x : c, ‖deriv (fun r => dist (σ r) x) r‖ₑ
  have hm : Measurable m := Measurable.iSup fun _ => (measurable_deriv _).eNorm
  have hprof (x : c) : LipschitzOnWith 1 (fun r => dist (σ r) x) (uIcc a b) := by
    have h := (LipschitzWith.dist_left (x : X)).comp_lipschitzOnWith hlip
    rwa [one_mul] at h
  have hm1 : ∀ᵐ r, r ∈ uIcc a b → m r ≤ 1 := by
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with r ha hb hr
    refine iSup_le fun x => ?_
    have h1 := norm_deriv_le_of_lipschitzOn (TauCeti.uIcc_mem_nhds_of_ne hr ha hb) (hprof x)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (by simpa using h1)
  have hfin : ∫⁻ r in Ι a b, m r ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ r in Ι a b, 1) ?_ (lintegral_mono_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (hm1.mono fun r hr h => hr (uIoc_subset_uIcc h))))
    simp [uIoc]
  -- The distances along `σ` are at most the integral of `m`.
  have hdist : ∀ s ∈ uIcc a b, ∀ u ∈ uIcc a b, edist (σ s) (σ u) ≤ ∫⁻ r in Ι s u, m r := by
    intro s hs u hu
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨x, hxc, hx⟩ := EMetric.mem_closure_iff.1 (hσc (mem_image_of_mem σ hs)) (ε / 2)
      (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne'))
    have h1 : ‖dist (σ u) x - dist (σ s) x‖ₑ ≤ ∫⁻ r in Ι s u, m r := by
      have h2 : AbsolutelyContinuousOnInterval (fun r => dist (σ r) x) s u :=
        ((hprof ⟨x, hxc⟩).mono (uIcc_subset_uIcc hs hu)).absolutelyContinuousOnInterval
      rw [← h2.integral_deriv_eq_sub, ← ofReal_norm,
        intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
      exact (eNorm_integral_le_lintegral_eNorm _).trans <| lintegral_mono fun r =>
        le_iSup (fun y : c => ‖deriv (fun r => dist (σ r) y) r‖ₑ) ⟨x, hxc⟩
    have h2 : edist (σ s) (σ u) ≤
        edist (σ s) x + edist (σ s) x + ‖dist (σ u) x - dist (σ s) x‖ₑ := by
      rw [edist_dist, edist_dist, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := dist_triangle_right (σ s) (σ u) x
      linarith [le_abs_self (dist (σ u) x - dist (σ s) x)]
    calc edist (σ s) (σ u) ≤ _ := h2
      _ ≤ (ε / 2 + ε / 2 : ℝ≥0∞) + ∫⁻ r in Ι s u, m r := by gcongr
      _ = (∫⁻ r in Ι s u, m r) + ε := by rw [ENNReal.add_halves, add_comm]
  have hdiff : ∀ᵐ r, ∀ x : c, r ∈ uIcc a b → DifferentiableAt ℝ (fun r => dist (σ r) x) r :=
    ae_all_iff.2 fun x => (hprof x).absolutelyContinuousOnInterval.ae_differentiableAt
  filter_upwards [TauCeti.ae_metricDerivative_le hm.aemeasurable hfin hdist,
    (ae_restrict_iff' measurableSet_uIcc).1 (HasConstantSpeedOnWith.ae_metricDerivative_eq hσ),
    hdiff, volume.ae_ne a, volume.ae_ne b]
    with t h1 h2 h3 hta htb ht
  have hmt : 1 ≤ m t := by simpa [h2 ht] using h1 ht
  have hnear : ∀ᶠ p : ℝ × ℝ in straddle t, p.1 ∈ uIcc a b ∧ p.2 ∈ uIcc a b ∧ p.1 < p.2 := by
    have h4 := TauCeti.uIcc_mem_nhds_of_ne ht hta htb
    have h5 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, t), p.1 ∈ uIcc a b ∧ p.2 ∈ uIcc a b :=
      ((continuous_fst.tendsto (t, t)).eventually h4).and
        ((continuous_snd.tendsto (t, t)).eventually h4)
    filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with p h6 h7
    exact ⟨h6.1, h6.2, h7.2.2⟩
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨x, hx⟩ := lt_iSup_iff.1 (lt_of_lt_of_le
      (show ENNReal.ofReal r < 1 from ENNReal.ofReal_lt_one.2 hr) hmt)
    rw [Real.eNorm_eq_ofReal_abs] at hx
    have hx' : r < |deriv (fun r => dist (σ r) x) t| := by
      by_contra hcon
      exact absurd hx (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 hcon)))
    have h4 := (h3 x ht).hasDerivAt.tendsto_straddle.abs
    filter_upwards [h4.eventually_const_lt hx', hnear] with p hp hp'
    refine hp.trans_le ?_
    have hpos : 0 < p.2 - p.1 := sub_pos.2 hp'.2.2
    rw [abs_div, abs_of_pos hpos]
    gcongr
    rw [dist_comm (σ p.1) (σ p.2)]
    exact abs_dist_sub_le (σ p.2) (σ p.1) (x : X)
  · filter_upwards [hnear] with p hp
    have hpos : 0 < p.2 - p.1 := sub_pos.2 hp.2.2
    refine lt_of_le_of_lt ((div_le_one₀ hpos).2 ?_) hr
    have h4 := hlip.dist_le_mul p.1 hp.1 p.2 hp.2.1
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_pos hpos] at h4

/-- **Null sets and nondecreasing functions**: for a continuous nondecreasing `V` and a null set
`N`, almost all `t` with `V t ∈ N` have no nonzero derivative. -/
theorem ae_deriv_eq_zero_of_mem_null {V : ℝ → ℝ} (hV : Continuous V) (hm : Monotone V) {N : Set ℝ}
    (hN : volume N = 0) : ∀ᵐ t, V t ∈ N → DifferentiableAt ℝ V t → deriv V t = 0 := by
  let N' := toMeasurable volume N
  let A : Set ℝ := {t | DifferentiableAt ℝ V t} ∩ (V ⁻¹' N' ∩ {t | 0 < deriv V t})
  have hA : MeasurableSet A := (measurableSet_of_differentiableAt ℝ V).inter
    ((hV.measurable (measurableSet_toMeasurable _ _)).inter
      (measurableSet_lt measurable_const (measurable_deriv V)))
  have h1 := lintegral_deriv_eq_volume_image_of_monotoneOn (f' := deriv V) hA
    (fun t ht => ht.1.hasDerivAt.hasDerivWithinAt) (hm.monotoneOn A)
  have h2 : volume (V '' A) = 0 := measure_mono_null
    (image_subset_iff.2 fun t ht => ht.2.1) ((measure_toMeasurable N).trans hN)
  rw [h2, setLIntegral_eq_zero_iff hA (measurable_deriv V).ennreal_ofReal] at h1
  filter_upwards [h1] with t ht htN hd
  by_contra hne
  have hpos : 0 < deriv V t := hm.deriv_nonneg.lt_of_ne' hne
  exact (ENNReal.ofReal_pos.2 hpos).ne' (ht ⟨hd, subset_toMeasurable _ _ htN, hpos⟩)

/-! ### Rectifiable paths -/

section Rectifiable

variable [MetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- **Length and distance of short pieces of a path of finite length.** For almost all `t` there is
`v ≥ 0` such that `L(γ, s, u) / (u - s)` and `d(γ s, γ u) / (u - s)` tend to `v` for the intervals
`[s, u]` that contain `t` and shrink to `t`. -/
theorem ae_exists_tendsto_length_div_and_dist_div (hγ : ContinuousOn γ (Icc a b))
    (hf : BoundedVariationOn γ (Icc a b)) : ∀ᵐ t, t ∈ Icc a b → ∃ v : ℝ, 0 ≤ v ∧
      Tendsto (fun p : ℝ × ℝ => (eVariationOn γ (Icc p.1 p.2)).toReal / (p.2 - p.1)) (straddle t)
        (𝓝 v) ∧
      Tendsto (fun p : ℝ × ℝ => dist (γ p.1) (γ p.2) / (p.2 - p.1)) (straddle t) (𝓝 v) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  obtain ⟨σ, ⟨φ, h1, h2, h3, h4⟩, hσ⟩ := exists_natural_Icc hab hγ hf
  set L := (eVariationOn γ (Icc a b)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  -- The arc length as a continuous nondecreasing function on `ℝ`.
  let V : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict φ)
  have hVφ (t : ℝ) (ht : t ∈ Icc a b) : V t = φ t := IccExtend_of_mem hab _ ht
  have hVc : Continuous V := h1.domRestrict.Icc_extend'
  have hVm : Monotone V := Monotone.IccExtend hab fun s t hst => h2 s.2 t.2 hst
  have hVL (t : ℝ) (ht : t ∈ Icc a b) : V t ∈ uIcc 0 L := by
    rw [hVφ t ht, uIcc_of_le hL, ← h3]
    exact mem_image_of_mem φ ht
  have hlen (s u : ℝ) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u) :
      (eVariationOn γ (Icc s u)).toReal = V u - V s := by
    have h5 : IsReparam γ (Icc s u) σ (Icc (φ s) (φ u)) :=
      ⟨φ, h1.mono (Icc_subset_Icc hs.1 hu.2), h2.mono (Icc_subset_Icc hs.1 hu.2),
        (h1.mono (Icc_subset_Icc hs.1 hu.2)).image_Icc_of_monotoneOn hsu
          (h2.mono (Icc_subset_Icc hs.1 hu.2)), h4.mono (Icc_subset_Icc hs.1 hu.2)⟩
    have h6 (t : ℝ) (ht : t ∈ Icc a b) : φ t ∈ Icc 0 L := h3 ▸ mem_image_of_mem φ ht
    rw [h5.eVariationOn_eq, (hasConstantSpeedOnWith_iff_of_ordConnected ordConnected_Icc).1 hσ
      _ (h6 s hs) _ (h6 u hu) (h2 hs hu hsu), hVφ s hs, hVφ u hu, NNReal.coe_one, one_mul,
      ENNReal.toReal_ofReal (sub_nonneg.2 (h2 hs hu hsu))]
  rw [← uIcc_of_le hL] at hσ
  have hnull := ae_deriv_eq_zero_of_mem_null hVc hVm
    (ae_iff.1 (ae_tendsto_dist_div_of_hasUnitSpeedOn hσ))
  filter_upwards [hVm.ae_differentiableAt, hnull, volume.ae_ne a, volume.ae_ne b]
    with t hd hn hta htb ht
  have hnear : ∀ᶠ p : ℝ × ℝ in straddle t, p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 < p.2 ∧
      p.1 ≤ t ∧ t ≤ p.2 := by
    have h5 : Icc a b ∈ 𝓝 t := Icc_mem_nhds (ht.1.lt_of_ne' hta) (ht.2.lt_of_ne htb)
    have h6 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, t), p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b :=
      ((continuous_fst.tendsto (t, t)).eventually h5).and
        ((continuous_snd.tendsto (t, t)).eventually h5)
    filter_upwards [nhdsWithin_le_nhds h6, self_mem_nhdsWithin] with p h6 h7
    exact ⟨h6.1, h6.2, h7.2.2, h7.1, h7.2.1⟩
  have hVd := hd.hasDerivAt.tendsto_straddle
  have hl : Tendsto (fun p : ℝ × ℝ => (eVariationOn γ (Icc p.1 p.2)).toReal / (p.2 - p.1))
      (straddle t) (𝓝 (deriv V t)) := by
    refine hVd.congr' ?_
    filter_upwards [hnear] with p hp
    rw [hlen _ _ hp.1 hp.2.1 hp.2.2.1.le]
  have hle (s u : ℝ) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u) :
      dist (γ s) (γ u) ≤ (eVariationOn γ (Icc s u)).toReal := by
    have h5 : BoundedVariationOn γ (Icc s u) := hf.mono (Icc_subset_Icc hs.1 hu.2)
    exact h5.dist_le (left_mem_Icc.2 hsu) (right_mem_Icc.2 hsu)
  refine ⟨deriv V t, hVm.deriv_nonneg, hl, ?_⟩
  rcases hVm.deriv_nonneg.eq_or_lt with h0 | h0
  · -- The speed is zero.
    rw [← h0] at hl ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [hnear] with p hp
      exact div_nonneg dist_nonneg (sub_nonneg.2 hp.2.2.1.le)
    · filter_upwards [hnear] with p hp
      exact div_le_div_of_nonneg_right (hle _ _ hp.1 hp.2.1 hp.2.2.1.le)
        (sub_nonneg.2 hp.2.2.1.le)
  · -- The speed is positive.
    have h5 : Tendsto (fun p : ℝ × ℝ => dist (σ p.1) (σ p.2) / (p.2 - p.1)) (straddle (V t))
        (𝓝 1) := by
      by_contra hcon
      exact h0.ne' (hn (fun h => hcon (h (hVL t ht))) hd)
    have hinc : ∀ᶠ p : ℝ × ℝ in straddle t, V p.1 < V p.2 := by
      filter_upwards [hVd.eventually_const_lt h0, hnear] with p hp hp'
      exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hp'.2.2.1)).1 hp)
    have h6 : Tendsto (fun p : ℝ × ℝ => (V p.1, V p.2)) (straddle t) (straddle (V t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun p : ℝ × ℝ => (V p.1, V p.2) := by fun_prop
        exact (this.tendsto (t, t)).mono_left nhdsWithin_le_nhds
      · filter_upwards [hinc, hnear] with p hp hp'
        exact ⟨hVm hp'.2.2.2.1, hVm hp'.2.2.2.2, hp⟩
    have h7 := (h5.comp h6).mul hVd
    rw [one_mul] at h7
    refine h7.congr' ?_
    filter_upwards [hinc, hnear] with p hp hp'
    simp only [Function.comp_apply]
    rw [hVφ _ hp'.1, hVφ _ hp'.2.1, ← Function.comp_apply (f := σ), ← h4 hp'.1,
      ← Function.comp_apply (f := σ), ← h4 hp'.2.1, ← hVφ _ hp'.1, ← hVφ _ hp'.2.1]
    exact div_mul_div_cancel₀ (sub_pos.2 hp).ne'

/-- **Length and distance of short pieces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 2.7.4). Let `γ` be a path of finite length on `[a, b]`. For almost all `t`,
either `L(γ, s, u) / (u - s)` tends to `0`, or `d(γ s, γ u) / L(γ, s, u)` tends to `1`, for the
intervals `[s, u]` that contain `t` and shrink to `t`. -/
theorem ae_tendsto_length_div_or_tendsto_dist_div_length (hγ : ContinuousOn γ (Icc a b))
    (hf : BoundedVariationOn γ (Icc a b)) : ∀ᵐ t, t ∈ Icc a b →
      Tendsto (fun p : ℝ × ℝ => (eVariationOn γ (Icc p.1 p.2)).toReal / (p.2 - p.1)) (straddle t)
        (𝓝 0) ∨
      Tendsto (fun p : ℝ × ℝ => dist (γ p.1) (γ p.2) / (eVariationOn γ (Icc p.1 p.2)).toReal)
        (straddle t) (𝓝 1) := by
  filter_upwards [ae_exists_tendsto_length_div_and_dist_div hγ hf] with t h ht
  obtain ⟨v, hv, h1, h2⟩ := h ht
  rcases hv.eq_or_lt with rfl | hv
  · exact .inl h1
  · refine .inr ?_
    have h3 := h2.div h1 hv.ne'
    rw [div_self hv.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact div_div_div_cancel_right₀ (sub_pos.2 hp.2.2).ne' _ _

/-- **A path of finite length has a speed at almost all parameters**: `d(γ t, γ (t + ε)) / |ε|`
has a limit for `ε → 0`, and `L(γ, t, t + ε) / |ε|` has the same limit. -/
theorem ae_exists_tendsto_dist_div (hγ : ContinuousOn γ (Icc a b))
    (hf : BoundedVariationOn γ (Icc a b)) : ∀ᵐ t, t ∈ Icc a b → ∃ v : ℝ, 0 ≤ v ∧
      Tendsto (fun ε => (eVariationOn γ (uIcc t (t + ε))).toReal / |ε|) (𝓝[≠] 0) (𝓝 v) ∧
      Tendsto (fun ε => dist (γ t) (γ (t + ε)) / |ε|) (𝓝[≠] 0) (𝓝 v) := by
  filter_upwards [ae_exists_tendsto_length_div_and_dist_div hγ hf] with t h ht
  obtain ⟨v, hv, h1, h2⟩ := h ht
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 (-0)) := continuous_neg.tendsto 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
      exact neg_pos.2 hε
  have hl := (tendsto_straddle_left t).comp hneg
  rw [← Iio_union_Ioi, nhdsWithin_union]
  refine ⟨v, hv, tendsto_sup.2 ⟨?_, ?_⟩, tendsto_sup.2 ⟨?_, ?_⟩⟩
  · refine (h1.comp hl).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
    simp only [Function.comp_apply]
    rw [uIcc_of_ge (by linarith), abs_of_neg hε]
    ring_nf
  · refine (h1.comp (tendsto_straddle_right t)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply]
    rw [uIcc_of_le (by linarith), abs_of_pos hε, add_sub_cancel_left]
  · refine (h2.comp hl).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
    simp only [Function.comp_apply]
    rw [abs_of_neg hε, dist_comm]
    ring_nf
  · refine (h2.comp (tendsto_straddle_right t)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply]
    rw [abs_of_pos hε, add_sub_cancel_left]

/-- **The one-sided form** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Corollary 2.7.5). For almost all `t` either `L(γ, t, t + ε) / |ε|` tends to `0`, or
`d(γ t, γ (t + ε)) / L(γ, t, t + ε)` tends to `1`, for `ε → 0`, `ε ≠ 0`. -/
theorem ae_tendsto_length_div_abs_or_tendsto_dist_div_length (hγ : ContinuousOn γ (Icc a b))
    (hf : BoundedVariationOn γ (Icc a b)) : ∀ᵐ t, t ∈ Icc a b →
      Tendsto (fun ε => (eVariationOn γ (uIcc t (t + ε))).toReal / |ε|) (𝓝[≠] 0) (𝓝 0) ∨
      Tendsto (fun ε => dist (γ t) (γ (t + ε)) / (eVariationOn γ (uIcc t (t + ε))).toReal)
        (𝓝[≠] 0) (𝓝 1) := by
  filter_upwards [ae_exists_tendsto_dist_div hγ hf] with t h ht
  obtain ⟨v, hv, h1, h2⟩ := h ht
  rcases hv.eq_or_lt with rfl | hv
  · exact .inl h1
  · refine .inr ?_
    have h3 := h2.div h1 hv.ne'
    rw [div_self hv.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_div_div_cancel_right₀ (abs_pos.2 hε).ne' _ _

end Rectifiable

end TopComb.MetricCurves
