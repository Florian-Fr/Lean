module

public import TopComb.LensSpace.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The mean phase of a map of the circle of degree one

A map `γ : S¹ → S¹` of degree one is `γ(z) = z c e^{i g(z)}` for a unique `c ∈ S¹`, the *mean
phase*, and a unique map `g : S¹ → ℝ` with mean value zero. The mean phase of `z ↦ γ(a z)` is
`a c`, and `c` and `g` depend continuously on `γ`.

* `TopComb.IsMeanPhase`: the pair `(c, g)` belongs to `γ`.
* `TopComb.exists_isMeanPhase`, `TopComb.IsMeanPhase.unique`: existence and uniqueness.
* `TopComb.IsMeanPhase.rotate`: composition with rotations.
* `TopComb.continuous_of_isMeanPhase`: dependence on parameters.
-/

@[expose] public section

noncomputable section

open Set Function Topology MeasureTheory Filter

namespace TopComb

/-- The invariant probability measure on the circle. -/
def circleMeasure : Measure Circle := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure circleMeasure :=
  ⟨by rw [circleMeasure, ← TopologicalSpace.PositiveCompacts.coe_top, Measure.haarMeasure_self]⟩

instance : Measure.IsMulLeftInvariant circleMeasure :=
  inferInstanceAs (Measure.IsMulLeftInvariant (Measure.haarMeasure ⊤))

theorem integrable_circle {g : Circle → ℝ} (hg : Continuous g) : Integrable g circleMeasure :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- **Mean phase**: `γ(z) = z c e^{i g(z)}`, where `g` is continuous with mean value zero. -/
structure IsMeanPhase (γ : Circle → Circle) (c : Circle) (g : Circle → ℝ) : Prop where
  continuous : Continuous g
  integral_eq : ∫ z, g z ∂circleMeasure = 0
  eq : ∀ z, γ z = z * c * Circle.exp (g z)

theorem exists_isMeanPhase (γ : C(Circle, Circle)) (h : γ.circleDegree = 1) :
    ∃ c g, IsMeanPhase γ c g := by
  obtain ⟨φ, hφ⟩ := exists_circle_eq_zpow_mul_exp γ
  refine ⟨Circle.exp (∫ z, φ z ∂circleMeasure), fun z ↦ φ z - ∫ z, φ z ∂circleMeasure,
    φ.continuous.sub continuous_const, ?_, fun z ↦ ?_⟩
  · rw [integral_sub (integrable_circle φ.continuous) (integrable_const _)]
    simp
  · rw [hφ, h, zpow_one, mul_assoc, ← Circle.exp_add]
    congr 2
    ring

/-- A real function on a connected space with `e^{i g} = c` is constant. -/
theorem exists_eq_const_of_exp_eq {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {g : Y → ℝ} (hg : Continuous g) {c : Circle} (h : ∀ y, Circle.exp (g y) = c) (y₀ y : Y) :
    g y = g y₀ := by
  have h1 : ∀ y, ∃ m : ℤ, g y = g y₀ + m * (2 * Real.pi) := fun y ↦ by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((h y).trans (h y₀).symm)
    exact ⟨m, hm⟩
  let f : Y → ℝ := fun y ↦ (g y - g y₀) / (2 * Real.pi)
  have hf : Continuous f := (hg.sub continuous_const).div_const _
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hfm : ∀ y, ∃ m : ℤ, f y = m := fun y ↦ by
    obtain ⟨m, hm⟩ := h1 y
    exact ⟨m, by simp only [f]; rw [hm]; field_simp; ring⟩
  have h2 : f y = f y₀ := by
    choose m hm using hfm
    have h3 : Continuous m := by
      rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
      exact hf.congr hm
    rw [hm, hm, h3.isConst_of_preconnectedSpace y y₀]
  simp only [f, sub_self, zero_div, div_eq_zero_iff, hpi, or_false] at h2
  linarith

namespace IsMeanPhase

variable {γ : Circle → Circle} {c c' : Circle} {g g' : Circle → ℝ}

theorem unique (h : IsMeanPhase γ c g) (h' : IsMeanPhase γ c' g') : c = c' ∧ g = g' := by
  have h1 : ∀ z, Circle.exp (g z - g' z) = c⁻¹ * c' := fun z ↦ by
    have h2 := (h.eq z).symm.trans (h'.eq z)
    rw [mul_assoc, mul_assoc, mul_right_inj] at h2
    rw [Circle.exp_sub, div_eq_iff_eq_mul, mul_assoc, ← h2, inv_mul_cancel_left]
  have h2 : ∀ z, g z - g' z = g 1 - g' 1 :=
    exists_eq_const_of_exp_eq (h.continuous.sub h'.continuous) h1 1
  have h3 : ∫ z, (g z - g' z) ∂circleMeasure = 0 := by
    rw [integral_sub (integrable_circle h.continuous) (integrable_circle h'.continuous),
      h.integral_eq, h'.integral_eq, sub_zero]
  have h4 : g 1 - g' 1 = 0 := by
    rw [integral_congr_ae (.of_forall h2)] at h3
    simpa using h3
  have h5 : g = g' := funext fun z ↦ sub_eq_zero.1 ((h2 z).trans h4)
  refine ⟨?_, h5⟩
  have h6 := h1 1
  rw [h4, Circle.exp_zero, eq_comm, inv_mul_eq_one] at h6
  exact h6

/-- **Rotations**: the mean phase of `z ↦ γ(a z)` is `a c`. -/
theorem rotate (h : IsMeanPhase γ c g) (a : Circle) :
    IsMeanPhase (fun z ↦ γ (a * z)) (a * c) (fun z ↦ g (a * z)) where
  continuous := h.continuous.comp (continuous_const.mul continuous_id)
  integral_eq := by rw [integral_mul_left_eq_self g a, h.integral_eq]
  eq z := by rw [h.eq, mul_comm a z, mul_assoc z a c]

end IsMeanPhase

/-- **The mean phase depends continuously on parameters.** -/
theorem continuous_of_isMeanPhase {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {Γ : T × Circle → Circle}
    (hΓ : Continuous Γ) {c : T → Circle} {g : T → Circle → ℝ}
    (h : ∀ t, IsMeanPhase (fun z ↦ Γ (t, z)) (c t) (g t)) :
    Continuous c ∧ Continuous fun p : T × Circle ↦ g p.1 p.2 := by
  -- Near `t₀` the quotient `Γ(t, z)/Γ(t₀, z)` has a small argument `ε(t, z)`.
  have key : ∀ t₀, ∃ U ∈ 𝓝 t₀, ∃ (m : T → ℝ) (ε : T × Circle → ℝ), ContinuousOn m U ∧
      ContinuousOn ε (U ×ˢ univ) ∧ ∀ t ∈ U, c t = c t₀ * Circle.exp (m t) ∧
        ∀ z, g t z = g t₀ z + ε (t, z) - m t := by
    intro t₀
    let q : T × Circle → Circle := fun p ↦ Γ p / Γ (t₀, p.2)
    have hq : Continuous q := hΓ.div' (hΓ.comp (continuous_const.prodMk continuous_snd))
    let O : Set (T × Circle) := {p | 0 < (q p : ℂ).re}
    have hO : IsOpen O :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp hq))
    have hO₀ : {t₀} ×ˢ (univ : Set Circle) ⊆ O := by
      rintro ⟨t, z⟩ ⟨rfl, -⟩
      simp [O, q]
    obtain ⟨U, V, hU, -, ht₀, hV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hO hO₀
    have hUO : ∀ t ∈ U, ∀ z, 0 < (q (t, z) : ℂ).re := fun t ht z ↦ hUV ⟨ht, hV (mem_univ z)⟩
    let ε : T × Circle → ℝ := fun p ↦ Complex.arg (q p)
    have hε : ContinuousOn ε (U ×ˢ univ) := fun p hp ↦ by
      refine ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (f := fun p ↦ (q p : ℂ))
        (Complex.continuousAt_arg (Or.inl (hUO p.1 hp.1 p.2)))
        (continuous_subtype_val.comp hq).continuousAt
    let m : T → ℝ := fun t ↦ ∫ z, ε (t, z) ∂circleMeasure
    have hεt : ∀ t ∈ U, Continuous fun z ↦ ε (t, z) := fun t ht ↦
      hε.comp_continuous (continuous_const.prodMk continuous_id) fun z ↦ ⟨ht, mem_univ _⟩
    have hm : ContinuousOn m U := by
      refine continuousOn_of_dominated (bound := fun _ ↦ Real.pi)
        (fun t ht ↦ (hεt t ht).aestronglyMeasurable) (fun t _ ↦ .of_forall fun z ↦ ?_)
        (integrable_const _) (.of_forall fun z ↦ hε.comp
          (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, mem_univ _⟩)
      exact Complex.abs_arg_le_pi _
    refine ⟨U, hU.mem_nhds (singleton_subset_iff.1 ht₀), m, ε, hm, hε, fun t ht ↦ ?_⟩
    have h1 : IsMeanPhase (fun z ↦ Γ (t, z)) (c t₀ * Circle.exp (m t))
        (fun z ↦ g t₀ z + ε (t, z) - m t) := by
      refine ⟨((h t₀).continuous.add (hεt t ht)).sub continuous_const, ?_, fun z ↦ ?_⟩
      · rw [integral_sub, integral_add (integrable_circle (h t₀).continuous)
          (integrable_circle (hεt t ht)), (h t₀).integral_eq]
        · simp [m]
        · exact (integrable_circle (h t₀).continuous).add (integrable_circle (hεt t ht))
        · exact integrable_const (m t)
      · have h2 : Γ (t, z) = Γ (t₀, z) * Circle.exp (ε (t, z)) := by
          have h3 : Circle.exp (ε (t, z)) = q (t, z) := Circle.exp_arg _
          rw [h3, mul_div_cancel]
        rw [h2, (h t₀).eq z, Circle.exp_sub, Circle.exp_add]
        simp only [div_eq_mul_inv]
        have h4 := mul_inv_cancel (Circle.exp (m t))
        calc _ = z * c t₀ * Circle.exp (g t₀ z) * Circle.exp (ε (t, z)) *
              (Circle.exp (m t) * (Circle.exp (m t))⁻¹) := by rw [h4, mul_one]
          _ = _ := by ac_rfl
    obtain ⟨h2, h3⟩ := (h t).unique h1
    exact ⟨h2, fun z ↦ congrFun h3 z⟩
  constructor
  · rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨U, hU, m, ε, hm, -, hc⟩ := key t₀
    refine ContinuousAt.congr (f := fun t ↦ c t₀ * Circle.exp (m t)) ?_ ?_
    · exact continuousAt_const.mul (Circle.exp.continuous.continuousAt.comp (hm.continuousAt hU))
    · filter_upwards [hU] with t ht using (hc t ht).1.symm
  · rw [continuous_iff_continuousAt]
    rintro ⟨t₀, z₀⟩
    obtain ⟨U, hU, m, ε, hm, hε, hc⟩ := key t₀
    have hU' : U ×ˢ (univ : Set Circle) ∈ 𝓝 (t₀, z₀) := prod_mem_nhds hU univ_mem
    refine ContinuousAt.congr (f := fun p : T × Circle ↦ g t₀ p.2 + ε p - m p.1) ?_ ?_
    · exact (((h t₀).continuous.comp continuous_snd).continuousAt.add
        (hε.continuousAt hU')).sub ((hm.continuousAt hU).comp continuousAt_fst)
    · filter_upwards [hU'] with p hp using ((hc p.1 hp.1).2 p.2).symm

end TopComb
