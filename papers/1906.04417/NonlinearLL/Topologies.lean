module

public import NonlinearLL.Spaces
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Topologies on `C^∞([0,1]; S¹)` (Section 2)

Propositions 2.1–2.4 of arXiv:1906.04417 and the claims of the diagram after Proposition 2.4.

* `Zp μ p`: the smooth circle-valued maps (`SmoothCircleMap`) with the `L^p` extended distance
  `‖h − k‖_{L^p(μ|[0,1])}` for a measure `μ` on `ℝ` and `1 ≤ p ≤ ∞`; `Z_p = Zp volume p`,
  `Z_{p,μ} = Zp μ p` and `Z_∞ = Zp volume ∞`. `Zp.equiv` is the identity between two of them.
* `d0inf`: the distance `d_{0,∞}`, and `Z0inf` the maps with it.
* **Proposition 2.1** (`proposition_2_1`): the `L^p` distances, `1 ≤ p < ∞`, induce the same
  topology; for every finite measure (`Zp.uniformContinuous_equiv_of_ne_top`).
* **Proposition 2.2** (`proposition_2_2`): `d_{0,∞}` is finite, symmetric, satisfies the triangle
  inequality, and vanishes exactly for maps equal on `[0,1]`.
* **Proposition 2.3** (`proposition_2_3`): `d_{0,∞}` and the `L¹` distance induce the same
  topology.
* **Proposition 2.4** (`proposition_2_4`): for a finite measure `μ ≪ λ`, the identity
  `Z₁ → Z_{1,μ}` is continuous.
* **The diagram** (`diagram_Zinf_Zp`, `not_continuous_Zp_Zinf`, `diagram_Zp_Zpμ`,
  `diagram_Zpμ_Zqμ`, `diagram_Z0inf_Z1μ`): `Z_∞ → Z_p` is continuous but its inverse is not;
  `Z_p → Z_{p,μ}` and `Z_{0,∞} → Z_{1,μ}` are continuous; the `Z_{p,μ}` are homeomorphic.

`Z₁` is the package's space: `Zp.isometry_of_volume_one` identifies the `L¹` distance of
`Zp volume 1` with the distance of `SmoothCircleMap`.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace NonlinearLL

/-! ### Two general facts -/

/-- A map between pseudo-emetric spaces with a modulus of continuity at `0` is uniformly
continuous. -/
theorem uniformContinuous_of_edist_lt_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {g : ℝ≥0∞ → ℝ≥0∞} (hg : Tendsto g (𝓝 0) (𝓝 0))
    (h : ∀ x y t, edist x y < t → edist (f x) (f y) ≤ g t) : UniformContinuous f := by
  rw [EMetric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := ENNReal.nhds_zero_basis.mem_iff.1 (hg (Iio_mem_nhds hε))
  refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
  obtain ⟨t, hxt, htδ⟩ := exists_between hxy
  exact (h x y t hxt).trans_lt (hsub htδ)

/-- A relatively open neighbourhood of a point of `[0,1]` has positive length. -/
theorem volume_Icc_inter_ball_pos {x₀ r : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    0 < volume (Icc (0 : ℝ) 1 ∩ Metric.ball x₀ r) := by
  set a := max 0 (x₀ - r / 2)
  set b := min 1 (x₀ + r / 2)
  have hab : a < b := by
    have := hx₀.1
    have := hx₀.2
    simp only [a, b, max_lt_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 ∩ Metric.ball x₀ r := fun x hx => by
    have h1 := le_max_right 0 (x₀ - r / 2)
    have h2 := min_le_right 1 (x₀ + r / 2)
    refine ⟨⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  calc 0 < volume (Icc a b) := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_pos.2 (by linarith)
    _ ≤ _ := measure_mono hsub

/-- Where a function continuous on `[0,1]` exceeds `c` at some point of `[0,1]`, it exceeds `c` on
a subset of `[0,1]` of positive length. -/
theorem volume_Icc_inter_lt_pos {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {x₀ c : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hc : c < g x₀) :
    0 < volume (Icc (0 : ℝ) 1 ∩ {x | c < g x}) := by
  have hev : ∀ᶠ x in 𝓝[Icc 0 1] x₀, c < g x := (hg x₀ hx₀).eventually (lt_mem_nhds hc)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hsub : Icc (0 : ℝ) 1 ∩ Metric.ball x₀ r ⊆ Icc (0 : ℝ) 1 ∩ {x | c < g x} :=
    fun x hx => ⟨hx.1, hball ⟨hx.2, hx.1⟩⟩
  exact (volume_Icc_inter_ball_pos hx₀ hr).trans_le (measure_mono hsub)

/-- For a function continuous on `[0,1]`, the essential supremum on `[0,1]` bounds every value. -/
theorem enorm_le_eLpNorm_top {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) : ‖f x₀‖ₑ ≤ eLpNorm f ∞ (volume.restrict (Icc 0 1)) := by
  rw [eLpNorm_exponent_top (hf.aestronglyMeasurable measurableSet_Icc)]
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hc : c.toReal < ‖f x₀‖ := by
    rw [← ofReal_norm] at hc2
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hc2) ENNReal.ofReal_ne_top).2 hc2 |>.trans_le
      (by rw [ENNReal.toReal_ofReal (norm_nonneg _)])
  have hpos := volume_Icc_inter_lt_pos hf.norm hx₀ hc
  have hae := ae_le_eLpNormEssSup (μ := volume.restrict (Icc (0 : ℝ) 1)) (f := f)
  rw [ae_iff] at hae
  have hsub : Icc (0 : ℝ) 1 ∩ {x | c.toReal < ‖f x‖} ⊆
      {x | ¬ ‖f x‖ₑ ≤ eLpNormEssSup f (volume.restrict (Icc 0 1))} := fun x hx => by
    simp only [mem_ofPred_eq, not_le]
    refine hc1.trans_le ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal (ne_top_of_lt hc2)]
    exact ENNReal.ofReal_le_ofReal hx.2.le
  have h0 := measure_mono_null hsub hae
  rw [Measure.restrict_apply' measurableSet_Icc] at h0
  have hsub' : Icc (0 : ℝ) 1 ∩ {x | c.toReal < ‖f x‖} ⊆
      Icc (0 : ℝ) 1 ∩ {x | c.toReal < ‖f x‖} ∩ Icc 0 1 := fun x hx => ⟨hx, hx.1⟩
  exact hpos.ne' (measure_mono_null hsub' h0)

/-- Absolute continuity in `ε`–`δ` form: for a finite measure `μ ≪ λ`, sets of small length have
small `μ`-measure. -/
theorem exists_pos_measure_lt_of_absolutelyContinuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ θ > 0, ∀ T : Set ℝ, volume T < θ → μ T < η := by
  have h := Measure.withDensity_rnDeriv_eq μ volume hμ
  have hfin : ∫⁻ x, μ.rnDeriv volume x ∂volume ≠ ∞ := by
    have := congrArg (fun m : Measure ℝ => m univ) h
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]
    exact measure_ne_top _ _
  obtain ⟨θ, hθ, hT⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin hη
  refine ⟨θ, hθ, fun T hT' => ?_⟩
  rw [← h, withDensity_apply' _ T]
  exact hT T hT'

/-- Values of maps to the unit circle are at extended distance at most `2`. -/
theorem SmoothCircleMap.edist_le_two (h k : SmoothCircleMap) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖h x - k x‖ₑ ≤ 2 := by
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖h x - k x‖ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by
        calc ‖h x - k x‖ ≤ ‖h x‖ + ‖k x‖ := norm_sub_le _ _
          _ = 2 := by rw [h.norm_eq_one hx, k.norm_eq_one hx]; norm_num)
    _ = 2 := by norm_num

/-! ### The spaces `Z_{p,μ}` -/

/-- The `L^p` extended distance `‖h − k‖_{L^p(μ|[0,1])}` of two representatives. -/
def lpEDist (μ : Measure ℝ) (p : ℝ≥0∞) (h k : ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm (h - k) p (μ.restrict (Icc 0 1))

/-- `Z_{p,μ}`: the smooth circle-valued maps with the `L^p` distance for the measure `μ`
restricted to `[0,1]`. `Z_p` is `Zp volume p`, and `Z_∞` is `Zp volume ∞`. -/
def Zp (_μ : Measure ℝ) (_p : ℝ≥0∞) : Type := SmoothCircleMap

namespace Zp

variable {μ ν : Measure ℝ} {p q : ℝ≥0∞}

/-- The identity map `Z_{p,μ} → Z_{q,ν}`. -/
def equiv (μ : Measure ℝ) (p : ℝ≥0∞) (ν : Measure ℝ) (q : ℝ≥0∞) : Zp μ p ≃ Zp ν q :=
  Equiv.refl SmoothCircleMap

/-- A smooth circle-valued map as an element of `Z_{p,μ}`. -/
def of (μ : Measure ℝ) (p : ℝ≥0∞) : SmoothCircleMap ≃ Zp μ p := Equiv.refl SmoothCircleMap

/-- The underlying smooth circle-valued map. -/
def toMap (h : Zp μ p) : SmoothCircleMap := h

@[simp] theorem toMap_of (h : SmoothCircleMap) : (of μ p h).toMap = h := rfl

theorem aestronglyMeasurable_sub (h k : SmoothCircleMap) :
    AEStronglyMeasurable (⇑h - ⇑k) (μ.restrict (Icc 0 1)) :=
  (h.continuousOn.sub k.continuousOn).aestronglyMeasurable measurableSet_Icc

instance [Fact (1 ≤ p)] : PseudoEMetricSpace (Zp μ p) where
  edist h k := lpEDist μ p h.toMap k.toMap
  edist_self h := by simp [lpEDist]
  edist_comm h k := eLpNorm_sub_comm _ _ _ _
  edist_triangle h k l := by
    unfold lpEDist
    rw [← sub_add_sub_cancel (⇑h.toMap) (⇑k.toMap)]
    exact eLpNorm_add_le Fact.out

theorem edist_def [Fact (1 ≤ p)] (h k : Zp μ p) :
    edist h k = eLpNorm (⇑h.toMap - ⇑k.toMap) p (μ.restrict (Icc 0 1)) := rfl

/-- `Z_{q,μ} → Z_{p,μ}` is uniformly continuous for `p ≤ q`, for a finite measure on `[0,1]`. -/
theorem uniformContinuous_equiv_of_le [IsFiniteMeasure (μ.restrict (Icc 0 1))] [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) : UniformContinuous (equiv μ q μ p) := by
  set C := (μ.restrict (Icc (0 : ℝ) 1)) univ ^ (1 / p.toReal - 1 / q.toReal)
  have hexp : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    rcases eq_or_ne q ∞ with rfl | hq
    · simp only [ENNReal.toReal_top, div_zero, sub_zero]
      positivity
    · have hp1 : 1 ≤ p := Fact.out
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by positivity) (ne_top_of_le_ne_top hq hpq)
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hp0 (ENNReal.toReal_mono hq hpq)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _)
  refine uniformContinuous_of_edist_lt_le (g := fun t => t * C) ?_ fun h k t hlt => ?_
  · simpa using ENNReal.Tendsto.mul_const (tendsto_id (x := 𝓝 (0 : ℝ≥0∞))) (Or.inr hC)
  · exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
      (aestronglyMeasurable_sub h.toMap k.toMap)).trans (mul_le_mul_left hlt.le _)

/-- The interpolation bound behind Proposition 2.1: for `1 ≤ p ≤ q < ∞` and maps to the unit
circle, `‖h − k‖_q ≤ (2^{q−p} ‖h − k‖_p^p)^{1/q}`. -/
theorem eLpNorm_le_of_lt [Fact (1 ≤ p)] (hpq : p ≤ q) (hq : q ≠ ∞) (h k : SmoothCircleMap) :
    eLpNorm (⇑h - ⇑k) q (μ.restrict (Icc 0 1)) ≤
      (2 ^ (q.toReal - p.toReal) * eLpNorm (⇑h - ⇑k) p (μ.restrict (Icc 0 1)) ^ p.toReal) ^
        (1 / q.toReal) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpq)).ne'
  have ha : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hab : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hmeas := aestronglyMeasurable_sub (μ := μ) h k
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hmeas]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [eLpNorm_eq_eLpNorm' hp0 hpt hmeas, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' ha,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have h2 : ‖(⇑h - ⇑k) x‖ₑ ≤ 2 := SmoothCircleMap.edist_le_two h k hx
  calc ‖(⇑h - ⇑k) x‖ₑ ^ q.toReal
      = ‖(⇑h - ⇑k) x‖ₑ ^ (q.toReal - p.toReal) * ‖(⇑h - ⇑k) x‖ₑ ^ p.toReal := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) ha.le, sub_add_cancel]
    _ ≤ 2 ^ (q.toReal - p.toReal) * ‖(⇑h - ⇑k) x‖ₑ ^ p.toReal :=
        mul_le_mul_left (ENNReal.rpow_le_rpow h2 (by linarith)) _

/-- `Z_{p,μ} → Z_{q,μ}` is uniformly continuous for `q < ∞`, for a finite measure on `[0,1]`. -/
theorem uniformContinuous_equiv_of_ne_top [IsFiniteMeasure (μ.restrict (Icc 0 1))]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq : q ≠ ∞) : UniformContinuous (equiv μ p μ q) := by
  rcases le_total q p with hqp | hpq
  · exact uniformContinuous_equiv_of_le hqp
  have hp1 : 1 ≤ p := Fact.out
  have ha : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' (ne_top_of_le_ne_top hq hpq)
  have hb : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (hp1.trans hpq)).ne' hq
  set g : ℝ≥0∞ → ℝ≥0∞ := fun t => (2 ^ (q.toReal - p.toReal) * t ^ p.toReal) ^ (1 / q.toReal)
  have hcont : Continuous g :=
    ENNReal.continuous_rpow_const.comp
      ((ENNReal.continuous_const_mul (by simp)).comp ENNReal.continuous_rpow_const)
  have hg0 : g 0 = 0 := by
    simp only [g, ENNReal.zero_rpow_of_pos ha, mul_zero]
    exact ENNReal.zero_rpow_of_pos (by positivity)
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have := hcont.tendsto 0
    rwa [hg0] at this
  refine uniformContinuous_of_edist_lt_le hg fun h k t hlt => ?_
  refine (eLpNorm_le_of_lt hpq hq h.toMap k.toMap).trans ?_
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  gcongr
  exact hlt.le

/-- `Z₁` is the package's space: the `L¹` distance of `Zp volume 1` is the distance of
`SmoothCircleMap`. -/
theorem isometry_of_volume_one : Isometry (of volume 1) := by
  refine fun h k => ?_
  change eLpNorm (⇑h - ⇑k) 1 (volume.restrict (Icc (0 : ℝ) 1)) = edist h k
  rw [edist_dist, SmoothCircleMap.dist_eq, l1Dist,
    eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_sub h k),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine (ofReal_integral_norm_eq_lintegral_eNorm ?_).symm
  exact (h.continuousOn.sub k.continuousOn).integrableOn_compact isCompact_Icc

end Zp

/-! ### The distance `d_{0,∞}` -/

/-- `δ` is admissible for `d_{0,∞}(h, k)`: `|h(x) − k(x)| < δ` for all `x ∈ [0,1] ∖ S`, for some
`S ⊆ [0,1]` of length `< δ`. -/
def D0infAdm (h k : ℝ → ℂ) (δ : ℝ≥0∞) : Prop :=
  0 < δ ∧ ∃ S ⊆ Icc (0 : ℝ) 1, volume S < δ ∧ ∀ x ∈ Icc (0 : ℝ) 1 \ S, edist (h x) (k x) < δ

/-- The distance `d_{0,∞}(h, k)`: the infimum of the admissible `δ`. -/
def d0inf (h k : ℝ → ℂ) : ℝ≥0∞ :=
  ⨅ δ ∈ {δ | D0infAdm h k δ}, δ

theorem d0inf_le {h k : ℝ → ℂ} {δ : ℝ≥0∞} (hδ : D0infAdm h k δ) : d0inf h k ≤ δ :=
  iInf₂_le δ hδ

theorem D0infAdm.mono {h k : ℝ → ℂ} {δ δ' : ℝ≥0∞} (hδ : D0infAdm h k δ) (hle : δ ≤ δ') :
    D0infAdm h k δ' := by
  obtain ⟨hpos, S, hS, hvol, hx⟩ := hδ
  exact ⟨hpos.trans_le hle, S, hS, hvol.trans_le hle, fun x hxS => (hx x hxS).trans_le hle⟩

theorem D0infAdm.of_d0inf_lt {h k : ℝ → ℂ} {δ : ℝ≥0∞} (hlt : d0inf h k < δ) :
    D0infAdm h k δ := by
  obtain ⟨δ', hlt'⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hδ', hδ'δ⟩ := iInf_lt_iff.1 hlt'
  exact D0infAdm.mono hδ' hδ'δ.le

theorem D0infAdm.symm {h k : ℝ → ℂ} {δ : ℝ≥0∞} (hδ : D0infAdm h k δ) : D0infAdm k h δ := by
  obtain ⟨hpos, S, hS, hvol, hx⟩ := hδ
  exact ⟨hpos, S, hS, hvol, fun x hxS => by rw [edist_comm]; exact hx x hxS⟩

theorem D0infAdm.trans {h k l : ℝ → ℂ} {δ₁ δ₂ : ℝ≥0∞} (h₁ : D0infAdm h k δ₁)
    (h₂ : D0infAdm k l δ₂) : D0infAdm h l (δ₁ + δ₂) := by
  obtain ⟨hpos₁, S₁, hS₁, hvol₁, hx₁⟩ := h₁
  obtain ⟨-, S₂, hS₂, hvol₂, hx₂⟩ := h₂
  refine ⟨hpos₁.trans_le le_self_add, S₁ ∪ S₂, union_subset hS₁ hS₂,
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_add hvol₁ hvol₂), fun x hx => ?_⟩
  have hx₁' := hx₁ x ⟨hx.1, fun h' => hx.2 (Or.inl h')⟩
  have hx₂' := hx₂ x ⟨hx.1, fun h' => hx.2 (Or.inr h')⟩
  exact (edist_triangle _ (k x) _).trans_lt (ENNReal.add_lt_add hx₁' hx₂')

theorem d0inf_eq_zero_of_eqOn {h k : ℝ → ℂ} (hhk : EqOn h k (Icc 0 1)) : d0inf h k = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  refine d0inf_le ⟨by simpa using hε, ∅, empty_subset _, by simpa using hε, fun x hx => ?_⟩
  rw [hhk hx.1, edist_self]
  simpa using hε

theorem d0inf_comm (h k : ℝ → ℂ) : d0inf h k = d0inf k h := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_iInf₂ fun δ hδ => d0inf_le (D0infAdm.symm hδ)

theorem d0inf_triangle (h k l : ℝ → ℂ) : d0inf h l ≤ d0inf h k + d0inf k l := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hε' : (ε : ℝ≥0∞) / 2 ≠ 0 := by simpa using hε.ne'
  have h₁ : d0inf h k ≠ ∞ := ne_top_of_le_ne_top hfin.ne le_self_add
  have h₂ : d0inf k l ≠ ∞ := ne_top_of_le_ne_top hfin.ne le_add_self
  have hadm := (D0infAdm.of_d0inf_lt (ENNReal.lt_add_right h₁ hε')).trans
    (D0infAdm.of_d0inf_lt (ENNReal.lt_add_right h₂ hε'))
  refine (d0inf_le hadm).trans (le_of_eq ?_)
  rw [add_add_add_comm, ENNReal.add_halves]

/-- `d_{0,∞}` vanishes exactly for maps equal on `[0,1]`. -/
theorem d0inf_eq_zero_iff (h k : SmoothCircleMap) : d0inf h k = 0 ↔ EqOn h k (Icc 0 1) := by
  refine ⟨fun h0 x₀ hx₀ => ?_, d0inf_eq_zero_of_eqOn⟩
  by_contra hne
  have hc : 0 < ‖h x₀ - k x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hpos := volume_Icc_inter_lt_pos (h.continuousOn.sub k.continuousOn).norm hx₀
    (half_lt_self hc)
  set A := Icc (0 : ℝ) 1 ∩ {x | ‖h x₀ - k x₀‖ / 2 < ‖h x - k x‖}
  set δ := min (ENNReal.ofReal (‖h x₀ - k x₀‖ / 2)) (volume A)
  have hδ : 0 < δ := lt_min (ENNReal.ofReal_pos.2 (by positivity)) hpos
  obtain ⟨-, S, -, hvol, hx⟩ := D0infAdm.of_d0inf_lt (h0 ▸ hδ : d0inf h k < δ)
  have hAS : A ⊆ S := fun x hxA => by
    by_contra hxS
    have h1 := (hx x ⟨hxA.1, hxS⟩).trans_le (min_le_left _ _)
    rw [edist_dist, dist_eq_norm] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h1 |>.not_gt hxA.2
  exact (measure_mono hAS).not_gt (hvol.trans_le (min_le_right _ _))

/-- `d_{0,∞}` is at most `2` on maps to the unit circle. -/
theorem d0inf_le_two (h k : SmoothCircleMap) : d0inf h k ≤ 2 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => d0inf_le ⟨by positivity, ∅,
    empty_subset _, by simp, fun x hx => ?_⟩
  rw [eDist_eq_eNorm_sub]
  exact (SmoothCircleMap.edist_le_two h k hx.1).trans_lt
    (ENNReal.lt_add_right (by norm_num) (by simpa using hε.ne'))

/-- `Z_{0,∞}`: the smooth circle-valued maps with the distance `d_{0,∞}`. -/
def Z0inf : Type := SmoothCircleMap

namespace Z0inf

/-- The underlying smooth circle-valued map. -/
def toMap (h : Z0inf) : SmoothCircleMap := h

instance : PseudoEMetricSpace Z0inf where
  edist h k := d0inf h.toMap k.toMap
  edist_self h := d0inf_eq_zero_of_eqOn fun _ _ => rfl
  edist_comm h k := d0inf_comm _ _
  edist_triangle h k l := d0inf_triangle _ _ _

/-- The identity map `Z_{0,∞} → Z_{p,μ}`. -/
def toZp (μ : Measure ℝ) (p : ℝ≥0∞) : Z0inf ≃ Zp μ p := Equiv.refl SmoothCircleMap

theorem edist_def (h k : Z0inf) : edist h k = d0inf h.toMap k.toMap := rfl

end Z0inf

/-! ### Propositions 2.1–2.4 -/

/-- **Proposition 2.1.** The `L^p` distances for `1 ≤ p < ∞` induce the same topology on
`C^∞([0,1]; S¹)`: the identity `Z_p → Z_q` is a homeomorphism. -/
theorem proposition_2_1 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    ∃ e : Zp volume p ≃ₜ Zp volume q, ⇑e = Zp.equiv volume p volume q :=
  ⟨⟨Zp.equiv volume p volume q, (Zp.uniformContinuous_equiv_of_ne_top hq).continuous,
    (Zp.uniformContinuous_equiv_of_ne_top hp).continuous⟩, rfl⟩

/-- **Proposition 2.2.** `d_{0,∞}` is a metric on `C^∞([0,1]; S¹)`: it is finite, symmetric,
satisfies the triangle inequality, and vanishes exactly for maps that agree on `[0,1]`. -/
theorem proposition_2_2 :
    (∀ h k : SmoothCircleMap, d0inf h k ≠ ∞) ∧ (∀ h k : SmoothCircleMap, d0inf h k = d0inf k h) ∧
      (∀ h k l : SmoothCircleMap, d0inf h l ≤ d0inf h k + d0inf k l) ∧
      ∀ h k : SmoothCircleMap, d0inf h k = 0 ↔ EqOn h k (Icc 0 1) :=
  ⟨fun h k => ne_top_of_le_ne_top (by norm_num) (d0inf_le_two h k), fun h k => d0inf_comm h k,
    fun h k l => d0inf_triangle h k l, d0inf_eq_zero_iff⟩

/-- `Z_{0,∞} → Z_{1,μ}` is uniformly continuous, for a finite measure `μ ≪ λ` on `[0,1]`: if
`d_{0,∞}(h, k) < t`, then `‖h − k‖_{L¹(μ)} ≤ 2 sup {μ(T) | λ(T) < t} + t μ([0,1])`. -/
theorem uniformContinuous_Z0inf_toZp_one {μ : Measure ℝ} [IsFiniteMeasure (μ.restrict (Icc 0 1))]
    (hμ : μ.restrict (Icc 0 1) ≪ volume) : UniformContinuous (Z0inf.toZp μ 1) := by
  set ν := μ.restrict (Icc (0 : ℝ) 1)
  set m : ℝ≥0∞ → ℝ≥0∞ := fun t => ⨆ (T : Set ℝ) (_ : volume T < t), ν T
  set g : ℝ≥0∞ → ℝ≥0∞ := fun t => 2 * m t + t * ν univ
  have hm : Tendsto m (𝓝 0) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨θ, hθ, hT⟩ := exists_pos_measure_lt_of_absolutelyContinuous hμ hη.ne'
    filter_upwards [Iio_mem_nhds hθ] with t ht
    exact iSup₂_le fun T hTt => (hT T (hTt.trans ht)).le
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul hm (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    have h2 := ENNReal.Tendsto.mul_const (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
      (Or.inr (measure_ne_top ν univ))
    simpa [g] using h1.add h2
  refine uniformContinuous_of_edist_lt_le hg fun h k t hlt => ?_
  obtain ⟨-, S, -, hvol, hx⟩ := D0infAdm.of_d0inf_lt (hlt : d0inf _ _ < t)
  set T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hvolT : volume T < t := by rwa [measure_toMeasurable]
  change eLpNorm (⇑h.toMap - ⇑k.toMap) 1 ν ≤ g t
  rw [eLpNorm_one_eq_lintegral_eNorm (Zp.aestronglyMeasurable_sub _ _)]
  calc ∫⁻ x, ‖(⇑h.toMap - ⇑k.toMap) x‖ₑ ∂ν
      ≤ ∫⁻ x, (T.indicator (fun _ => (2 : ℝ≥0∞)) x + t) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hxI
        by_cases hxS : x ∈ S
        · rw [indicator_of_mem (subset_toMeasurable _ _ hxS)]
          exact (SmoothCircleMap.edist_le_two _ _ hxI).trans le_self_add
        · rw [Pi.sub_apply, ← eDist_eq_eNorm_sub]
          exact (hx x ⟨hxI, hxS⟩).le.trans le_add_self
    _ = 2 * ν T + t * ν univ := by
        rw [lintegral_add_left (measurable_const.indicator hT), lintegral_indicator_const hT,
          lintegral_const, mul_comm t]
    _ ≤ g t := by
        have : ν T ≤ m t := le_iSup₂ (f := fun (T : Set ℝ) (_ : volume T < t) => ν T) T hvolT
        show 2 * ν T + t * ν univ ≤ 2 * m t + t * ν univ
        gcongr

/-- `Z₁ → Z_{0,∞}` is uniformly continuous: if `‖h − k‖₁ < ε²`, then `d_{0,∞}(h, k) ≤ ε`
(Markov's inequality). -/
theorem uniformContinuous_Zp_one_toZ0inf :
    UniformContinuous (Z0inf.toZp volume 1).symm := by
  rw [EMetric.uniformContinuous_iff]
  intro ε₀ hε₀
  set ε : ℝ≥0∞ := min ε₀ 1 / 2
  have hε : 0 < ε := ENNReal.div_pos (lt_min hε₀ one_pos).ne' (by norm_num)
  have hεlt : ε < ε₀ := (ENNReal.half_lt_self (lt_min hε₀ one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))).trans_le (min_le_left _ _)
  refine ⟨ε * ε, ENNReal.mul_pos hε.ne' hε.ne', fun {h k} hhk => ?_⟩
  refine lt_of_le_of_lt ?_ hεlt
  change d0inf h.toMap k.toMap ≤ ε
  set f : ℝ → ℝ≥0∞ := fun x => ‖h.toMap x - k.toMap x‖ₑ
  have hint : ∫⁻ x, f x ∂(volume.restrict (Icc 0 1)) < ε * ε := by
    have := hhk
    rwa [Zp.edist_def, eLpNorm_one_eq_lintegral_eNorm (Zp.aestronglyMeasurable_sub _ _)] at this
  have hmarkov := mul_meas_ge_le_lintegral₀
    ((Zp.aestronglyMeasurable_sub (μ := volume) h.toMap k.toMap).eNorm) ε
  rw [Measure.restrict_apply' measurableSet_Icc] at hmarkov
  have hvol : volume ({x | ε ≤ f x} ∩ Icc 0 1) < ε := by
    by_contra hge
    push Not at hge
    have : ε * ε ≤ ε * volume ({x | ε ≤ f x} ∩ Icc 0 1) := by gcongr
    exact (hmarkov.trans_lt hint).not_ge this
  refine d0inf_le ⟨hε, {x | ε ≤ f x} ∩ Icc 0 1, inter_subset_right, hvol, fun x hx => ?_⟩
  rw [eDist_eq_eNorm_sub]
  by_contra hge
  exact hx.2 ⟨not_lt.1 hge, hx.1⟩

/-- **Proposition 2.3.** `d_{0,∞}` and the `L¹` norm induce the same topology on
`C^∞([0,1]; S¹)`: the identity `Z_{0,∞} → Z₁` is a homeomorphism. -/
theorem proposition_2_3 : ∃ e : Z0inf ≃ₜ Zp volume 1, ⇑e = Z0inf.toZp volume 1 :=
  ⟨⟨Z0inf.toZp volume 1,
    (uniformContinuous_Z0inf_toZp_one Measure.restrict_le_self.absolutelyContinuous).continuous,
    uniformContinuous_Zp_one_toZ0inf.continuous⟩, rfl⟩

/-- **Proposition 2.4.** For a finite measure `μ` on `[0,1]` that is absolutely continuous with
respect to Lebesgue measure, the identity `Z₁ → Z_{1,μ}` is continuous. -/
theorem proposition_2_4 {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    Continuous (Zp.equiv volume 1 μ 1) :=
  ((uniformContinuous_Z0inf_toZp_one
    (Measure.restrict_le_self.absolutelyContinuous.trans hμ)).comp
    uniformContinuous_Zp_one_toZ0inf).continuous

/-! ### The diagram after Proposition 2.4 -/

/-- The diagram: `Z_∞ → Z_p` is continuous for every `1 ≤ p ≤ ∞`. -/
theorem diagram_Zinf_Zp {p : ℝ≥0∞} [Fact (1 ≤ p)] : Continuous (Zp.equiv volume ∞ volume p) :=
  (Zp.uniformContinuous_equiv_of_le le_top).continuous

/-- The maps `x ↦ exp(iπxⁿ)`: `L¹`-close to the constant `1`, at sup-distance `2` from it. -/
def spike (n : ℕ) : SmoothCircleMap :=
  ⟨fun x => Complex.exp (Complex.I * ((Real.pi * x ^ n : ℝ) : ℂ)), by
    have h1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) fun x : ℝ => Real.pi * x ^ n := by fun_prop
    have h2 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞))
        fun x : ℝ => Complex.I * ((Real.pi * x ^ n : ℝ) : ℂ) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1)
    exact (Complex.contDiff_exp.comp h2).contDiffOn, fun x _ => by
    change ‖Complex.exp (Complex.I * ((Real.pi * x ^ n : ℝ) : ℂ))‖ = 1
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _⟩

/-- The constant map `1`. -/
def one : SmoothCircleMap := SmoothCircleMap.const 1 (by simp)

theorem edist_spike_one_le (n : ℕ) :
    edist (Zp.of volume 1 (spike n)) (Zp.of volume 1 one) ≤
      ENNReal.ofReal (Real.pi * (1 / ((n : ℝ) + 1))) := by
  rw [Zp.isometry_of_volume_one.edist_eq, edist_dist, SmoothCircleMap.dist_eq, l1Dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint : ∫ x in (0 : ℝ)..1, Real.pi * x ^ n = Real.pi * (1 / ((n : ℝ) + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  rw [← hint]
  refine intervalIntegral.integral_mono_on zero_le_one ?_
    ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 1) fun x hx => ?_
  · exact ((spike n).continuousOn.sub one.continuousOn).norm.intervalIntegrable_of_Icc
      zero_le_one
  · change ‖Complex.exp (Complex.I * ((Real.pi * x ^ n : ℝ) : ℂ)) - 1‖ ≤ Real.pi * x ^ n
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hx.1; positivity)]

theorem two_le_edist_spike_one (n : ℕ) :
    2 ≤ edist (Zp.of volume ∞ (spike n)) (Zp.of volume ∞ one) := by
  rw [Zp.edist_def]
  refine le_trans (le_of_eq ?_)
    (enorm_le_eLpNorm_top ((spike n).continuousOn.sub one.continuousOn) (x₀ := 1) (by simp))
  change (2 : ℝ≥0∞) = ‖Complex.exp (Complex.I * ((Real.pi * 1 ^ n : ℝ) : ℂ)) - 1‖ₑ
  rw [one_pow, mul_one, mul_comm, Complex.exp_pi_mul_I, ← ofReal_norm]
  norm_num

/-- The diagram: the inverse `Z_p → Z_∞` of `Z_∞ → Z_p` is not continuous, for `1 ≤ p < ∞`; so
`Z_∞ → Z_p` is not a homeomorphism. -/
theorem not_continuous_Zp_Zinf {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ Continuous (Zp.equiv volume p volume ∞) := by
  intro hcont
  have hc : Continuous ((Zp.equiv volume p volume ∞) ∘ (Zp.equiv volume 1 volume p)) :=
    hcont.comp (Zp.uniformContinuous_equiv_of_ne_top hp).continuous
  rw [EMetric.continuous_iff] at hc
  obtain ⟨δ, hδ, hball⟩ := hc (Zp.of volume 1 one) 1 one_pos
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.pi * (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Real.pi
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hδ)).exists
  have h1 := hball _ ((edist_spike_one_le n).trans_lt hn)
  exact (two_le_edist_spike_one n).not_gt (h1.trans (by norm_num))

/-- The diagram: the `Z_{p,μ}`, `1 ≤ p < ∞`, are homeomorphic through the identity, for a finite
measure `μ` on `[0,1]`. -/
theorem diagram_Zpμ_Zqμ {μ : Measure ℝ} [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    ∃ e : Zp μ p ≃ₜ Zp μ q, ⇑e = Zp.equiv μ p μ q :=
  ⟨⟨Zp.equiv μ p μ q, (Zp.uniformContinuous_equiv_of_ne_top hq).continuous,
    (Zp.uniformContinuous_equiv_of_ne_top hp).continuous⟩, rfl⟩

/-- The diagram: `Z_p → Z_{p,μ}` is continuous for `1 ≤ p < ∞` and a finite measure `μ ≪ λ` on
`[0,1]`. -/
theorem diagram_Zp_Zpμ {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) : Continuous (Zp.equiv volume p μ p) :=
  ((Zp.uniformContinuous_equiv_of_ne_top (μ := μ) (p := 1) hp).continuous.comp
    (proposition_2_4 hμ)).comp
    (Zp.uniformContinuous_equiv_of_ne_top (μ := volume) (q := 1) ENNReal.one_ne_top).continuous

/-- The diagram: `Z_{0,∞} → Z_{1,μ}` is continuous for a finite measure `μ ≪ λ` on `[0,1]`. -/
theorem diagram_Z0inf_Z1μ {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    Continuous (Z0inf.toZp μ 1) :=
  (uniformContinuous_Z0inf_toZp_one
    (Measure.restrict_le_self.absolutelyContinuous.trans hμ)).continuous

end NonlinearLL
