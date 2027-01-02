module

public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

/-!
# Continuity of masses of moving sets for weakly continuous families of measures

Let `μ t` be finite measures on a space `Ω` that depend continuously on a parameter `t` in the
weak topology, and let `g t x` be a function that is continuous in both variables.

* `TopComb.MassPartition.eventually_measureReal_setOf_nonneg_lt`: the mass `μ t {x | 0 ≤ g t x}` is
  upper semicontinuous in `t`. This is the portmanteau theorem for closed sets that move with the
  parameter: for `t` near `t₀` all sets `{x | 0 ≤ g t x}` are in one closed set whose mass for
  `μ t₀` is close to that of `{x | 0 ≤ g t₀ x}`.
* `TopComb.MassPartition.continuous_signedMass`: if the sets `{x | g t x = 0}` are null sets, then
  `μ t {x | 0 < g t x} - μ t {x | g t x < 0}` is continuous in `t`.

Reference for the portmanteau theorem: P. Billingsley, *Convergence of probability measures*,
Theorem 2.1. The parameters are in an arbitrary first-countable space.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace TopComb.MassPartition

variable {T Ω : Type*} [TopologicalSpace T] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

/-- **Upper semicontinuity of the mass of a moving closed set.** Let `μ t` be finite measures that
are continuous in `t` in the weak topology, and let `g t x` be continuous in `(t, x)`. For `t` near
`t₀` the mass `μ t {x | 0 ≤ g t x}` is smaller than `μ t₀ {x | 0 ≤ g t₀ x} + ε`. -/
theorem eventually_measureReal_setOf_nonneg_lt [HasOuterApproxClosed Ω]
    [FirstCountableTopology T] {μ : T → FiniteMeasure Ω} (hμ : Continuous μ) {g : T → Ω → ℝ}
    (hg : Continuous (Function.uncurry g)) (t₀ : T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, (μ t : Measure Ω).real {x | 0 ≤ g t x} <
      (μ t₀ : Measure Ω).real {x | 0 ≤ g t₀ x} + ε := by
  obtain ⟨U, hU⟩ := (𝓝 t₀).exists_antitone_basis
  let F : ℕ → Set Ω := fun n => closure (⋃ t ∈ U n, {x | 0 ≤ g t x})
  have hF : Antitone F := fun m n h => closure_mono (biUnion_mono (hU.2 h) fun _ _ => Subset.rfl)
  have hinter : ⋂ n, F n = {x | 0 ≤ g t₀ x} := by
    refine Subset.antisymm (fun x hx => ?_) (subset_iInter fun n x hx =>
      subset_closure (mem_biUnion (mem_of_mem_nhds (hU.1.mem_of_mem trivial)) hx))
    by_contra hlt
    have hnhds : ∀ᶠ p in 𝓝 t₀ ×ˢ 𝓝 x, g p.1 p.2 < 0 := by
      rw [← nhds_prod_eq]
      exact (hg.tendsto (t₀, x)).eventually (gt_mem_nhds (not_le.1 hlt))
    obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hnhds
    obtain ⟨n, -, hn⟩ := hU.1.mem_iff.1 hA
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hx n) _ hB
    obtain ⟨t, ht, hty⟩ := mem_iUnion₂.1 hy'
    exact absurd (hAB (hn ht) hy) (not_lt.2 hty)
  have hlim := tendsto_measure_iInter_atTop (μ := (μ t₀ : Measure Ω))
    (fun n => (isClosed_closure (s := ⋃ t ∈ U n, {x | 0 ≤ g t x})).measurableSet.nullMeasurableSet)
    hF ⟨0, measure_ne_top _ _⟩
  change Tendsto (fun n => (μ t₀ : Measure Ω) (F n)) atTop _ at hlim
  rw [show (⋂ n, closure (⋃ t ∈ U n, {x | 0 ≤ g t x})) = {x | 0 ≤ g t₀ x} from hinter] at hlim
  have hfin : (μ t₀ : Measure Ω) {x | 0 ≤ g t₀ x} ≠ ⊤ := measure_ne_top _ _
  have hlt : (μ t₀ : Measure Ω) {x | 0 ≤ g t₀ x} <
      (μ t₀ : Measure Ω) {x | 0 ≤ g t₀ x} + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  have hsup := (FiniteMeasure.limsup_measure_closed_le_of_tendsto (hμ.tendsto t₀)
    (isClosed_closure (s := ⋃ t ∈ U n, {x | 0 ≤ g t x}))).trans_lt hn
  filter_upwards [eventually_lt_of_limsup_lt hsup, hU.1.mem_of_mem (i := n) trivial] with t ht htU
  have hle : (μ t : Measure Ω) {x | 0 ≤ g t x} <
      (μ t₀ : Measure Ω) {x | 0 ≤ g t₀ x} + ENNReal.ofReal ε :=
    (measure_mono fun x hx => subset_closure (mem_biUnion htU hx)).trans_lt ht
  have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩)).2 hle
  rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at this

/-- The mass of `{g > 0}` minus the mass of `{g < 0}`. -/
def signedMass (μ : Measure Ω) (g : Ω → ℝ) : ℝ :=
  μ.real {x | 0 < g x} - μ.real {x | g x < 0}

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
theorem signedMass_neg (μ : Measure Ω) (g : Ω → ℝ) :
    signedMass μ (fun x => -g x) = -signedMass μ g := by
  simp [signedMass]

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
/-- The signed mass increases with the function. -/
theorem signedMass_mono (μ : Measure Ω) [IsFiniteMeasure μ] {g h : Ω → ℝ} (hgh : ∀ x, g x ≤ h x) :
    signedMass μ g ≤ signedMass μ h :=
  sub_le_sub (measureReal_mono fun x (hx : 0 < g x) => hx.trans_le (hgh x))
    (measureReal_mono fun x (hx : h x < 0) => (hgh x).trans_lt hx)

/-- If the zero set of `g` is a null set, then `{g > 0}` and `{g < 0}` have the total mass. -/
theorem measureReal_pos_add_neg (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Continuous g) (h0 : μ {x | g x = 0} = 0) :
    μ.real {x | 0 < g x} + μ.real {x | g x < 0} = μ.real univ := by
  have hle : μ.real {x | g x ≤ 0} = μ.real {x | g x < 0} := by
    refine measureReal_congr (ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) h0, ?_⟩)
    · exact le_antisymm hx.1 (not_lt.1 hx.2)
    · exact measure_mono_null (fun x hx => (hx.2 (show g x ≤ 0 from le_of_lt hx.1)).elim)
        measure_empty
  have hcompl : {x | g x ≤ 0} = {x | 0 < g x}ᶜ := by ext x; simp
  rw [← hle, hcompl, measureReal_add_measureReal_compl (measurableSet_lt measurable_const
    hg.measurable)]

/-- If `{g > 0}` and `{g < 0}` have the same mass and the zero set of `g` is a null set, then both
have half of the total mass. -/
theorem measureReal_eq_half_of_signedMass_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Continuous g) (h0 : μ {x | g x = 0} = 0) (h : signedMass μ g = 0) :
    μ.real {x | 0 < g x} = μ.real univ / 2 ∧ μ.real {x | g x < 0} = μ.real univ / 2 := by
  have h1 := measureReal_pos_add_neg μ hg h0
  simp only [signedMass] at h
  constructor <;> linarith

/-- Let the level sets of `φ` be null sets. If `{φ < b}` has at most the mass of `{φ > b}` for every
`b`, then the measure is zero. -/
theorem measureReal_univ_eq_zero_of_signedMass_nonpos (μ : Measure Ω) [IsFiniteMeasure μ]
    {φ : Ω → ℝ} (hφ : Continuous φ) (h0 : ∀ b, μ {x | b - φ x = 0} = 0)
    (h : ∀ b, signedMass μ (fun x => b - φ x) ≤ 0) : μ.real univ = 0 := by
  have hle (n : ℕ) : μ.real {x | 0 < (n : ℝ) - φ x} ≤ μ.real univ / 2 := by
    have hc : Continuous fun x => (n : ℝ) - φ x := continuous_const.sub hφ
    have h1 := measureReal_pos_add_neg μ hc (h0 n)
    have h2 := h n
    simp only [signedMass] at h2
    linarith
  have hmono : Monotone fun n : ℕ => {x | 0 < (n : ℝ) - φ x} := fun m n hmn x hx => by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hx : 0 < (m : ℝ) - φ x := hx
    exact (by linarith : 0 < (n : ℝ) - φ x)
  have hU : ⋃ n : ℕ, {x | 0 < (n : ℝ) - φ x} = univ := eq_univ_of_forall fun x => by
    obtain ⟨n, hn⟩ := exists_nat_gt (φ x)
    exact mem_iUnion.2 ⟨n, sub_pos.2 hn⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at hlim
  have h2 : μ.real univ ≤ μ.real univ / 2 :=
    le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim)
      (Eventually.of_forall hle)
  linarith [measureReal_nonneg (μ := μ) (s := univ)]

/-- **Continuity of the signed mass.** Let `μ t` be finite measures that are continuous in `t` in
the weak topology, and let `g t x` be continuous in `(t, x)` such that `{x | g t x = 0}` is a null
set of `μ t` for every `t`. Then `μ t {x | 0 < g t x} - μ t {x | g t x < 0}` is continuous in
`t`. -/
theorem continuous_signedMass [HasOuterApproxClosed Ω] [FirstCountableTopology T]
    {μ : T → FiniteMeasure Ω} (hμ : Continuous μ) {g : T → Ω → ℝ}
    (hg : Continuous (Function.uncurry g)) (h0 : ∀ t, (μ t : Measure Ω) {x | g t x = 0} = 0) :
    Continuous fun t => signedMass (μ t : Measure Ω) (g t) := by
  have hc (t : T) : Continuous (g t) := hg.comp (Continuous.prodMk_right t)
  have hneg : Continuous (Function.uncurry fun t x => -g t x) := hg.neg
  have key {g : T → Ω → ℝ} (h0 : ∀ t, (μ t : Measure Ω) {x | g t x = 0} = 0) (t : T) :
      (μ t : Measure Ω).real {x | 0 ≤ g t x} = (μ t : Measure Ω).real {x | 0 < g t x} := by
    refine measureReal_congr (ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) (h0 t), ?_⟩)
    · exact (le_antisymm (not_lt.1 hx.2) hx.1)
    · exact measure_mono_null (fun x hx => (hx.2 (show 0 ≤ g t x from le_of_lt hx.1)).elim)
        measure_empty
  have hm : Continuous fun t => (μ t : Measure Ω).real univ :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hμ)
  refine continuous_iff_continuousAt.2 fun t₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := eventually_measureReal_setOf_nonneg_lt hμ hg t₀ (ε := ε / 4) (by positivity)
  have h2 := eventually_measureReal_setOf_nonneg_lt hμ hneg t₀ (ε := ε / 4) (by positivity)
  have h3 := Metric.tendsto_nhds.1 (hm.tendsto t₀) (ε / 4) (by positivity)
  filter_upwards [h1, h2, h3] with t h1 h2 h3
  rw [key h0, key h0] at h1
  have hn (t : T) : (μ t : Measure Ω) {x | -g t x = 0} = 0 := by simpa using h0 t
  rw [key hn, key hn] at h2
  simp only [Left.neg_pos_iff] at h2
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  have e := measureReal_pos_add_neg (μ t : Measure Ω) (hc t) (h0 t)
  have e₀ := measureReal_pos_add_neg (μ t₀ : Measure Ω) (hc t₀) (h0 t₀)
  simp only [signedMass]
  constructor <;> linarith

end TopComb.MassPartition
