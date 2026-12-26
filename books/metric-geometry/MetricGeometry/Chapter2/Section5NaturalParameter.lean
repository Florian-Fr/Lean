module

public import TopComb.MetricCurves.NaturalParameter

/-!
# Chapter 2, Section 5: natural parametrizations

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.5.1, pp. 45–47.

A path parametrized by arc length on `I` is `HasUnitSpeedOn γ I`, and a path with constant speed `v`
is `HasConstantSpeedOnWith γ I v`. Curves and paths are as in `Section5Curves`.
-/

@[expose] public section

open Set TauCeti TopComb.MetricCurves
open scoped ENNReal NNReal

namespace MetricGeometry

/-- **Definition 2.5.7** (p. 45): a parametrization on the interval `I` is natural if the length of
the piece on `[t, t']` is `t' - t` for all `t ≤ t'` in `I`. -/
theorem definition_2_5_7 {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {I : Set ℝ}
    (hI : I.OrdConnected) : HasUnitSpeedOn γ I ↔ ∀ t ∈ I, ∀ t' ∈ I, t ≤ t' →
      eVariationOn γ (Icc t t') = ENNReal.ofReal (t' - t) := by
  have h := hasConstantSpeedOnWith_iff_of_ordConnected (γ := γ) (v := 1) hI
  simp only [NNReal.coe_one, one_mul] at h
  exact h

/-- **Remark 2.5.8** (p. 46): it suffices to check that the length between a fixed `a ∈ I` and `t`
is `|t - a|` for all `t ∈ I`. -/
theorem remark_2_5_8 {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {I : Set ℝ}
    (hI : I.OrdConnected) {a : ℝ} (ha : a ∈ I) : HasUnitSpeedOn γ I ↔ ∀ t ∈ I,
      eVariationOn γ (uIcc a t) = ENNReal.ofReal |t - a| := by
  have h := hasConstantSpeedOnWith_iff_base (γ := γ) (v := 1) hI ha
  simp only [NNReal.coe_one, one_mul] at h
  exact h

/-- **Section 2.5.1** (p. 46): a parametrization has constant speed `v` if the length of the piece
on `[t, t']` is `v (t' - t)` for all `t ≤ t'` in `I`. -/
theorem section_2_5_1_constantSpeed {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {I : Set ℝ}
    (hI : I.OrdConnected) {v : ℝ≥0} : HasConstantSpeedOnWith γ I v ↔ ∀ t ∈ I, ∀ t' ∈ I, t ≤ t' →
      eVariationOn γ (Icc t t') = ENNReal.ofReal (v * (t' - t)) :=
  hasConstantSpeedOnWith_iff_of_ordConnected hI

section

variable {X : Type*} [EMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- **Proposition 2.5.9** (p. 46): a path `γ` of finite length `L` on `[a, b]` is `γ = δ ∘ φ` for a
natural parametrization `δ` on `[0, L]` and a nondecreasing continuous map `φ` from `[a, b]` onto
`[0, L]`. -/
theorem proposition_2_5_9 (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hf : eVariationOn γ (Icc a b) ≠ ∞) : ∃ (δ : ℝ → X) (φ : ℝ → ℝ),
      HasUnitSpeedOn δ (Icc 0 (eVariationOn γ (Icc a b)).toReal) ∧ ContinuousOn φ (Icc a b) ∧
        MonotoneOn φ (Icc a b) ∧ φ '' Icc a b = Icc 0 (eVariationOn γ (Icc a b)).toReal ∧
          ∀ t ∈ Icc a b, γ t = δ (φ t) := by
  obtain ⟨δ, ⟨φ, h1, h2, h3, h4⟩, h5⟩ := exists_natural_Icc hab hγ hf
  exact ⟨δ, φ, h5, h1, h2, h3, h4⟩

/-- **Proposition 2.5.9** (p. 46) for any interval: a path with finite length on each compact
interval of its domain has a natural parametrization. -/
theorem proposition_2_5_9_interval {c : ParamCurve X}
    (hc : LocallyBoundedVariationOn c.toFun c.dom) :
    ∃ d : ParamCurve X, c.IsReparam d ∧ HasUnitSpeedOn d.toFun d.dom :=
  ParamCurve.IsLocallyRectifiable.exists_natural hc

/-- **Exercise 2.5.10** (p. 46): two natural parametrizations of a curve differ by a translation
`t ↦ t + b` of the parameter. -/
theorem exercise_2_5_10 {c d : ParamCurve X} (hc : HasUnitSpeedOn c.toFun c.dom)
    (hd : HasUnitSpeedOn d.toFun d.dom) (h : Curve.mk c = Curve.mk d) :
    ∃ b : ℝ, (fun t => t + b) '' c.dom = d.dom ∧ ∀ t ∈ c.dom, c.toFun t = d.toFun (t + b) :=
  exists_forall_eq_add_of_hasUnitSpeedOn hc hd h

/-- **Exercise 2.5.11** (p. 46): for `v > 0` each path of finite length `L` has a parametrization
with constant speed `v`, on `[0, L / v]`. -/
theorem exercise_2_5_11 (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hf : eVariationOn γ (Icc a b) ≠ ∞) {v : ℝ≥0} (hv : 0 < v) : ∃ (δ : ℝ → X) (φ : ℝ → ℝ),
      HasConstantSpeedOnWith δ (Icc 0 ((eVariationOn γ (Icc a b)).toReal / v)) v ∧
        ContinuousOn φ (Icc a b) ∧ MonotoneOn φ (Icc a b) ∧
          φ '' Icc a b = Icc 0 ((eVariationOn γ (Icc a b)).toReal / v) ∧
            ∀ t ∈ Icc a b, γ t = δ (φ t) := by
  obtain ⟨δ, ⟨φ, h1, h2, h3, h4⟩, h5⟩ := exists_constantSpeed hab hγ hf hv.ne'
  exact ⟨δ, φ, h5, h1, h2, h3, h4⟩

end

/-- **Exercise 2.5.12** (p. 47): a length space that is homeomorphic to a segment is isometric to a
segment. -/
theorem exercise_2_5_12 {X : Type*} [EMetricSpace X] [IsLengthSpace X] {a b : ℝ} (hab : a ≤ b)
    (e : X ≃ₜ Icc a b) : ∃ L : ℝ, 0 ≤ L ∧ Nonempty (X ≃ᵢ Icc 0 L) :=
  exists_isometryEquiv_Icc_of_homeomorph hab e

end MetricGeometry
