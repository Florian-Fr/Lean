module

public import TopComb.MetricCurves.SimpleCurves
public import TopComb.MetricCurves.Convergence
import TauCeti.Analysis.ConstantSpeed

/-!
# Chapter 2, Section 5: curves as classes of paths

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 2.5.1 and 2.5.2,
pp. 44–48.

A path on an interval is a `TopComb.MetricCurves.ParamCurve X`: a map `ℝ → X` that is continuous on
a nonempty interval `dom` of the real line. The interval may be open, closed or half-open, and
bounded or not. An unparametrized curve is an element of `TopComb.MetricCurves.Curve X`. The length
of a path is `eVariationOn γ I`.
-/

@[expose] public section

open Set Filter TopComb.MetricCurves
open scoped Topology ENNReal NNReal

namespace MetricGeometry

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- **Definition 2.5.1** (p. 44), a change of variable: `γ₁ = γ₂ ∘ φ` for a nondecreasing continuous
map `φ` from `I₁` onto `I₂`. -/
theorem definition_2_5_1_change {c d : ParamCurve X} : c.IsReparam d ↔ ∃ φ : ℝ → ℝ,
    ContinuousOn φ c.dom ∧ MonotoneOn φ c.dom ∧ φ '' c.dom = d.dom ∧
      ∀ t ∈ c.dom, c.toFun t = d.toFun (φ t) := Iff.rfl

/-- **Definition 2.5.1** (p. 44): two paths represent the same curve if and only if they are related
by the minimal equivalence relation that relates a path with each of its changes of variable. -/
theorem definition_2_5_1 {c d : ParamCurve X} :
    Curve.mk c = Curve.mk d ↔ ∀ r : ParamCurve X → ParamCurve X → Prop, Equivalence r →
      (∀ c d, c.IsReparam d → r c d) → r c d := by
  rw [Curve.mk_eq_mk_iff_eqvGen]
  refine ⟨fun h r hr hr' => ?_, fun h => h _ (Relation.EqvGen.is_equivalence _) fun _ _ => .rel _ _⟩
  induction h with
  | rel c d h => exact hr' c d h
  | refl c => exact hr.refl c
  | symm c d _ ih => exact hr.symm ih
  | trans c d e _ _ ih ih' => exact hr.trans ih ih'

/-- **Remark 2.5.2** (p. 44): two paths represent the same curve if and only if there is a finite
sequence of paths from one to the other such that of two neighbours one is a change of variable of
the other. -/
theorem remark_2_5_2 {c d : ParamCurve X} : Curve.mk c = Curve.mk d ↔
    Relation.ReflTransGen (fun c d : ParamCurve X => c.IsReparam d ∨ d.IsReparam c) c d := by
  rw [Curve.mk_eq_mk_iff_eqvGen, ← Relation.EqvGen.reflTransGen_symmGen]
  rfl

end Topological

section Metric

variable {X : Type*} [EMetricSpace X] {c d : ParamCurve X}

omit [EMetricSpace X] in
/-- **Exercise 2.5.3** (p. 45), the definition: a path on `I` is never locally constant if it is not
constant on any interval `[a, b] ⊆ I` with `a ≠ b`. -/
theorem exercise_2_5_3_definition {γ : ℝ → X} {I : Set ℝ} : NeverLocallyConstantOn γ I ↔
    ¬ ∃ a b, a < b ∧ Icc a b ⊆ I ∧ ∀ t ∈ Icc a b, γ t = γ a := by
  unfold NeverLocallyConstantOn
  push Not
  rfl

/-- **Exercise 2.5.3** (a) (p. 45): every curve has a never locally constant parametrization, and
each path is a change of variable of it. -/
theorem exercise_2_5_3_a (c : ParamCurve X) :
    ∃ d : ParamCurve X, c.IsReparam d ∧ NeverLocallyConstantOn d.toFun d.dom :=
  Curve.exists_neverLocallyConstantOn c

/-- **Exercise 2.5.3** (b) (p. 45): two paths represent the same curve if and only if both are
changes of variable of one path. -/
theorem exercise_2_5_3_b :
    Curve.mk c = Curve.mk d ↔ ∃ e : ParamCurve X, c.IsReparam e ∧ d.IsReparam e :=
  Curve.mk_eq_mk_iff_exists_common

/-- **Exercise 2.5.3** (c) (p. 45): two paths `γ₁ : I₁ → X` and `γ₂ : I₂ → X` represent the same
curve if and only if there are changes of variable `φ₁ : J → I₁` and `φ₂ : J → I₂` of an interval
`J` with `γ₁ ∘ φ₁ = γ₂ ∘ φ₂`. -/
theorem exercise_2_5_3_c : Curve.mk c = Curve.mk d ↔ ∃ (J : Set ℝ) (φ₁ φ₂ : ℝ → ℝ),
    J.OrdConnected ∧ J.Nonempty ∧ ContinuousOn φ₁ J ∧ ContinuousOn φ₂ J ∧ MonotoneOn φ₁ J ∧
      MonotoneOn φ₂ J ∧ φ₁ '' J = c.dom ∧ φ₂ '' J = d.dom ∧
        ∀ t ∈ J, c.toFun (φ₁ t) = d.toFun (φ₂ t) := by
  constructor
  · rw [Curve.mk_eq_mk_iff_exists_common_source]
    rintro ⟨φ₁, φ₂, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨univ, φ₁, φ₂, ordConnected_univ, univ_nonempty, h1.continuousOn, h2.continuousOn,
      h3.monotoneOn _, h4.monotoneOn _, by rwa [image_univ], by rwa [image_univ],
      fun t _ => congrFun h7 t⟩
  · rintro ⟨J, φ₁, φ₂, hJ, -, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨e, he, heJ, he'⟩ := ParamCurve.exists_isReparam_comp c hJ h1 h3 h5
    refine (Curve.mk_eq_mk_of_isReparam he').symm.trans (Curve.mk_eq_mk_of_isReparam ?_)
    exact ⟨φ₂, heJ ▸ h2, heJ ▸ h4, heJ ▸ h6, fun t ht => by
      rw [he]
      exact h7 t (heJ ▸ ht)⟩

/-- **Section 2.5.1** (p. 45): all parametrizations of a curve have the same length. -/
theorem section_2_5_1_length (h : Curve.mk c = Curve.mk d) :
    eVariationOn c.toFun c.dom = eVariationOn d.toFun d.dom := by
  rw [← Curve.length_mk, h, Curve.length_mk]

omit [EMetricSpace X] in
/-- **Definition 2.5.4** (p. 45): a path on `[a, b]` is simple if the preimage of every point is an
interval, which may be empty or a point. -/
theorem definition_2_5_4 {γ : ℝ → X} {a b : ℝ} :
    IsSimpleOn γ (Icc a b) ↔ ∀ p : X, (Icc a b ∩ γ ⁻¹' {p}).OrdConnected := Iff.rfl

/-- **Exercise 2.5.5** (p. 45): if one parametrization of a curve is simple, then so are all other
parametrizations. -/
theorem exercise_2_5_5 (h : Curve.mk c = Curve.mk d) (hc : IsSimpleOn c.toFun c.dom) :
    IsSimpleOn d.toFun d.dom := by
  rwa [← Curve.isSimple_mk, ← h, Curve.isSimple_mk]

/-- **Exercise 2.5.6** (p. 45): two simple paths on compact intervals with the same image represent
the same curve, or this holds after the change of variable `t ↦ -t` in one of them. -/
theorem exercise_2_5_6 (hc : IsSimpleOn c.toFun c.dom) (hd : IsSimpleOn d.toFun d.dom)
    (hcI : IsCompact c.dom) (hdI : IsCompact d.dom) (h : c.toFun '' c.dom = d.toFun '' d.dom) :
    Curve.mk c = Curve.mk d ∨ ∃ e : ParamCurve X, e.toFun = (fun t => d.toFun (-t)) ∧
      e.dom = (fun t => -t) ⁻¹' d.dom ∧ Curve.mk c = Curve.mk e :=
  (Curve.eq_or_eq_reverse_of_image_eq hc hd hcI hdI h).imp_right fun h => ⟨d.reverse, rfl, rfl, h⟩

/-- **Definition 2.5.13** (p. 47): the curves `c n` converge uniformly to the curve `γ` if there are
parametrizations of all these curves on one interval that converge uniformly to a parametrization
of `γ`. -/
theorem definition_2_5_13 {c : ℕ → Curve X} {γ : Curve X} : Curve.ConvergesUniformly c atTop γ ↔
    ∃ (p : ℕ → ParamCurve X) (q : ParamCurve X), (∀ n, Curve.mk (p n) = c n) ∧ Curve.mk q = γ ∧
      (∀ n, (p n).dom = q.dom) ∧ ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ q.dom,
        edist (q.toFun t) ((p n).toFun t) < ε := by
  unfold Curve.ConvergesUniformly
  refine exists_congr fun p => exists_congr fun q => ?_
  rw [EMetric.tendstoUniformlyOn_iff]
  simp only [eventually_atTop]

/-- **Theorem 2.5.14** (p. 47), Arzelà–Ascoli: in a compact metric space every sequence of curves on
compact intervals with uniformly bounded lengths has a uniformly convergent subsequence. The length
of the limit is at most each bound of the lengths. -/
theorem theorem_2_5_14 [CompactSpace X] {c : ℕ → Curve X} (hc : ∀ n, (c n).IsCompact) {C : ℝ≥0}
    (h : ∀ n, (c n).length ≤ C) : ∃ (γ : Curve X) (k : ℕ → ℕ), StrictMono k ∧ γ.IsCompact ∧
      γ.length ≤ C ∧ Curve.ConvergesUniformly (fun n => c (k n)) atTop γ :=
  Curve.exists_subseq_convergesUniformly hc ENNReal.coe_ne_top h

/-- **Theorem 2.5.14** (p. 47), the form for paths `γ n : [a n, b n] → X`: there are
parametrizations `δ n` with constant speed on `[0, 1]` such that a subsequence converges uniformly
on `[0, 1]` to a Lipschitz path. -/
theorem theorem_2_5_14_paths [CompactSpace X] {γ : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hab : ∀ n, a n ≤ b n) (hγ : ∀ n, ContinuousOn (γ n) (Icc (a n) (b n))) {C : ℝ≥0}
    (h : ∀ n, eVariationOn (γ n) (Icc (a n) (b n)) ≤ C) :
    ∃ (δ : ℕ → ℝ → X) (σ : ℝ → X) (k : ℕ → ℕ),
      (∀ n, ∃ c d : ParamCurve X, c.toFun = γ n ∧ c.dom = Icc (a n) (b n) ∧ d.toFun = δ n ∧
        d.dom = Icc 0 1 ∧ Curve.mk c = Curve.mk d) ∧ StrictMono k ∧
      LipschitzOnWith C σ (Icc 0 1) ∧ TendstoUniformlyOn (fun n => δ (k n)) σ atTop (Icc 0 1) := by
  have hf (n : ℕ) : BoundedVariationOn (γ n) (Icc (a n) (b n)) :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (h n)
  choose δ hδ hs _ _ _ using fun n => exists_constantSpeed_unitInterval (hab n) (hγ n) (hf n)
  obtain ⟨σ, k, hk, hσ, -, hlim⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
    isCompact_univ (fun n => (HasConstantSpeedOnWith.lipschitzOnWith (hs n)).weaken
      (by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hf n)]
        exact h n)) fun n => mapsTo_univ _ _
  refine ⟨δ, σ, k, fun n => ?_, hk, hσ, hlim⟩
  obtain ⟨d, hd, hdI, hd'⟩ := hδ n
  let c : ParamCurve X := ⟨γ n, _, nonempty_Icc.2 (hab n), ordConnected_Icc, hγ n⟩
  exact ⟨c, d, rfl, rfl, hd, hdI, hd' c rfl rfl⟩

end Metric

end MetricGeometry
