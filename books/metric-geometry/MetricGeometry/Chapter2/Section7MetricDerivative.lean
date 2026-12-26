module

public import TopComb.MetricCurves.SpeedAlternative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.CantorFunction
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import Mathlib.Tactic.Linarith

/-!
# Chapter 2, Section 7: the speed of Lipschitz and rectifiable curves

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.7, pp. 55–58.

For a path `γ` on `I` the speed at `t` is the limit of `d(γ(s), γ(t)) / |s - t|` for `s → t` in `I`,
`s ≠ t`. A curve is rectifiable if its length is finite.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.MetricCurves
open scoped Topology ENNReal NNReal

namespace MetricGeometry

/-- **Definition 2.7.1** (p. 55): the path `γ` on `I` has the speed `v` at `t`. -/
def HasSpeed {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (I : Set ℝ) (t v : ℝ) : Prop :=
  Tendsto (fun s => dist (γ s) (γ t) / |s - t|) (𝓝[I \ {t}] t) (𝓝 v)

/-- **Definition 2.7.1** (p. 55): the speed is the limit of `d(γ(t), γ(t + ε)) / |ε|` for `ε → 0`
with `ε ≠ 0` and `t + ε ∈ I`. -/
theorem definition_2_7_1 {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {I : Set ℝ} {t v : ℝ} :
    HasSpeed γ I t v ↔ Tendsto (fun ε => dist (γ t) (γ (t + ε)) / |ε|)
      (𝓝[{ε | ε ≠ 0 ∧ t + ε ∈ I}] 0) (𝓝 v) := by
  have h := (Homeomorph.addLeft t).isEmbedding.map_nhdsWithin_eq {ε | ε ≠ 0 ∧ t + ε ∈ I} 0
  have himg : (Homeomorph.addLeft t) '' {ε | ε ≠ 0 ∧ t + ε ∈ I} = I \ {t} := by
    ext s
    constructor
    · rintro ⟨ε, ⟨h0, h1⟩, rfl⟩
      exact ⟨h1, fun h2 => h0 (by simpa using h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨s - t, ⟨sub_ne_zero.2 h2, by simpa using h1⟩, by simp⟩
  have h' : map (fun ε => t + ε) (𝓝[{ε | ε ≠ 0 ∧ t + ε ∈ I}] 0) = 𝓝[I \ {t}] t := by
    rw [← himg]
    exact h.trans (congrArg (fun x => 𝓝[_] x) (add_zero t))
  rw [HasSpeed, ← h', tendsto_map'_iff]
  refine tendsto_congr fun ε => ?_
  simp [dist_comm]

/-- **Exercise 2.7.2** (p. 55): a path in a normed space that is differentiable at `t`, with
derivative `w`, has the speed `|w|` at `t`. -/
theorem exercise_2_7_2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : ℝ → V} {I : Set ℝ}
    {t : ℝ} {w : V} (h : HasDerivWithinAt γ w I t) : HasSpeed γ I t ‖w‖ := by
  refine (hasDerivWithinAt_iff_tendsto_slope.1 h).norm.congr fun s => ?_
  rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, dist_eq_norm, inv_mul_eq_div]

/-- The pairs `(ε, ε')` with `ε, ε' ≥ 0`, not both zero, that tend to `(0, 0)`. -/
def smallPairs : Filter (ℝ × ℝ) := 𝓝[{p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2}] (0, 0)

theorem tendsto_smallPairs (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (t - p.1, t + p.2)) smallPairs (straddle t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun p : ℝ × ℝ => (t - p.1, t + p.2) := by fun_prop
    have h1 := h.tendsto (0, 0)
    simp only [sub_zero, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩

section

variable {X : Type*} [MetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- **Theorem 2.7.4** (p. 55): let `γ` be a curve of finite length on `[a, b]`. For almost all
`t ∈ [a, b]`, for `ε, ε' → 0` with `ε, ε' ≥ 0` not both zero, either
`L(γ, t - ε, t + ε') / (ε + ε')` tends to `0`, or `d(γ(t - ε), γ(t + ε')) / L(γ, t - ε, t + ε')`
tends to `1`. -/
theorem theorem_2_7_4 (hγ : ContinuousOn γ (Icc a b)) (hf : eVariationOn γ (Icc a b) ≠ ∞) :
    ∀ᵐ t, t ∈ Icc a b →
      Tendsto (fun p : ℝ × ℝ =>
        (eVariationOn γ (Icc (t - p.1) (t + p.2))).toReal / (p.1 + p.2)) smallPairs (𝓝 0) ∨
      Tendsto (fun p : ℝ × ℝ => dist (γ (t - p.1)) (γ (t + p.2)) /
        (eVariationOn γ (Icc (t - p.1) (t + p.2))).toReal) smallPairs (𝓝 1) := by
  filter_upwards [ae_tendsto_length_div_or_tendsto_dist_div_length hγ hf] with t h ht
  refine (h ht).imp (fun h => ?_) fun h => h.comp (tendsto_smallPairs t)
  refine (h.comp (tendsto_smallPairs t)).congr fun p => ?_
  simp only [Function.comp_apply]
  congr 1
  ring

/-- **Corollary 2.7.5** (p. 56): for almost all `t ∈ [a, b]` either `L(γ, t, t + ε) / |ε|` tends to
`0`, or `d(γ(t), γ(t + ε)) / L(γ, t, t + ε)` tends to `1`, for `ε → 0`, `ε ≠ 0`. For `ε < 0` the
interval is `[t + ε, t]`. -/
theorem corollary_2_7_5 (hγ : ContinuousOn γ (Icc a b)) (hf : eVariationOn γ (Icc a b) ≠ ∞) :
    ∀ᵐ t, t ∈ Icc a b →
      Tendsto (fun ε => (eVariationOn γ (uIcc t (t + ε))).toReal / |ε|) (𝓝[≠] 0) (𝓝 0) ∨
      Tendsto (fun ε => dist (γ t) (γ (t + ε)) / (eVariationOn γ (uIcc t (t + ε))).toReal)
        (𝓝[≠] 0) (𝓝 1) :=
  ae_tendsto_length_div_abs_or_tendsto_dist_div_length hγ hf

/-- **Section 2.7** (p. 55), the existence of the speed for each curve of finite length: the speed
exists for almost all `t ∈ [a, b]`. -/
theorem section_2_7_speed_ae (hγ : ContinuousOn γ (Icc a b)) (hf : eVariationOn γ (Icc a b) ≠ ∞) :
    ∀ᵐ t, t ∈ Icc a b → ∃ v, HasSpeed γ (Icc a b) t v := by
  filter_upwards [ae_exists_tendsto_dist_div hγ hf] with t h ht
  obtain ⟨v, -, -, h⟩ := h ht
  exact ⟨v, definition_2_7_1.2 (h.mono_left (nhdsWithin_mono _ fun ε hε => hε.1))⟩

/-- **Theorem 2.7.6** (p. 57): a Lipschitz curve on `[a, b]` has a speed `v t` for almost all
`t ∈ [a, b]`, and its length is the Lebesgue integral of the speed. -/
theorem theorem_2_7_6 (hab : a ≤ b) {C : ℝ≥0} (hγ : LipschitzOnWith C γ (Icc a b)) :
    ∃ v : ℝ → ℝ, IntervalIntegrable v volume a b ∧
      (∀ᵐ t, t ∈ Icc a b → HasSpeed γ (Icc a b) t (v t)) ∧
        eVariationOn γ (Icc a b) = ENNReal.ofReal (∫ t in a..b, v t) := by
  rw [← uIcc_of_le hab] at hγ
  have hac := hγ.absolutelyContinuousOnInterval
  have hfin := hac.lintegral_metricDerivative_lt_top
  have hm := hac.aemeasurable_metricDerivative
  have hv : IntegrableOn (fun t => (TauCeti.metricDerivative γ t).toReal) (uIoc a b) :=
    integrable_toReal_of_lintegral_ne_top hm hfin.ne
  have hC : ∀ᵐ t, t ∈ uIcc a b → TauCeti.metricDerivative γ t ≤ C := by
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with t hta htb ht
    exact hγ.metricDerivative_le (TauCeti.uIcc_mem_nhds_of_ne ht hta htb)
  refine ⟨fun t => (TauCeti.metricDerivative γ t).toReal, intervalIntegrable_iff.2 hv, ?_, ?_⟩
  · rw [← uIcc_of_le hab]
    filter_upwards [hac.ae_tendsto_metricDerivative, hC] with t h1 h2 ht
    have hne := ne_top_of_le_ne_top ENNReal.coe_ne_top (h2 ht)
    have h3 := (ENNReal.tendsto_toReal hne).comp (h1 ht)
    have hsub : uIcc a b \ {t} ⊆ {t}ᶜ := fun s hs => hs.2
    refine (h3.mono_left (nhdsWithin_mono t hsub)).congr fun s => ?_
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_div, edist_dist, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]
  · rw [← uIcc_of_le hab, hac.eVariationOn_eq_lintegral_metricDerivative,
      intervalIntegral.integral_of_le hab, ← uIoc_of_le hab, integral_toReal hm
        (ae_lt_top' hm hfin.ne), ENNReal.ofReal_toReal hfin.ne]

end

/-- **Exercise 2.7.7** (p. 58): there is a nonconstant curve in the plane with speed `0` almost
everywhere, for example `t ↦ (C(t), 0)` on `[0, 1]` for the Cantor function `C`. -/
theorem exercise_2_7_7 : ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), Continuous γ ∧
    γ 0 = !₂[0, 0] ∧ γ 1 = !₂[1, 0] ∧ ∀ᵐ t, HasSpeed γ (Icc 0 1) t 0 := by
  refine ⟨fun t => TauCeti.cantorFunction t • !₂[1, 0], by fun_prop, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp
  · filter_upwards [TauCeti.ae_hasDerivAt_cantorFunction] with t ht
    have h := exercise_2_7_2 (I := Icc 0 1)
      (ht.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt
    simpa using h

end MetricGeometry
