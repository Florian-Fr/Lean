module

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.MetricSpace.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# The Gromov–Wasserstein distance of metric measure spaces

For probability measures `μ` on `X` and `ν` on `Y`, `TopComb.gromovWassersteinDist p μ ν` is half
of the infimum, over the couplings `π` of `μ` and `ν`, of the `L^p (π ⊗ π)` norm of
`|d (x, x') - d (y, y')|`. The main results are from F. Mémoli, *Gromov–Wasserstein distances and
the metric approach to object matching*, Found. Comput. Math. 11 (2011), 417–487, Section 5.

* `TopComb.gromovWassersteinDist_eq_zero_iff`: the distance of two probability measures of full
  support on complete separable metric spaces vanishes exactly when there is an isometry between the
  spaces that maps one measure to the other. With `TopComb.gromovWassersteinDist_comm`,
  `TopComb.gromovWassersteinDist_triangle` and `TopComb.gromovWassersteinDist_ne_top` it is a metric
  on isomorphism classes of compact metric measure spaces.
* `TopComb.gromovWassersteinDist_le_transportationDist`: it is at most the distance
  `TopComb.transportationDist` of K.-T. Sturm (*On the geometry of metric measure spaces I*, Acta
  Math. 196 (2006), 65–131), in which both spaces are placed in a common space, and
  `TopComb.transportationDist_top_eq`: for `p = ∞` both distances agree.
* `TopComb.gromovWassersteinDist_le_wassersteinEDist`: for two measures on one space it is at most
  their Wasserstein distance.
* `TopComb.ghDist_le_gromovWassersteinDist_top`: for `p = ∞` and compact spaces it is at least the
  Gromov–Hausdorff distance.
* `TopComb.tendsto_gromovWassersteinDist_iff`: for `1 ≤ p < ∞`, both distances have the same
  convergent sequences with a compact limit, so they give the same topology.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric TauCeti
open scoped ENNReal

namespace TopComb

variable {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {p q : ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}

/-- The difference of the distances of two pairs of points. -/
def distGap (z z' : X × Y) : ℝ≥0∞ := edist (dist z.1 z'.1) (dist z.2 z'.2)

/-- The distortion of a coupling: the `L^p` norm of the difference of the distances. -/
def couplingDistortion (p : ℝ≥0∞) (π : Measure (X × Y)) : ℝ≥0∞ :=
  eLpNorm (fun q : (X × Y) × (X × Y) ↦ distGap q.1 q.2) p (π.prod π)

/-- The **Gromov–Wasserstein distance** of two metric spaces with measures: half of the infimum of
the distortions of the couplings. -/
def gromovWassersteinDist (p : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  (⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν), couplingDistortion p π) / 2

/-- The distance between a point of the first and a point of the second space for a metric on the
disjoint union. -/
def crossDist (d : MetricSpace (X ⊕ Y)) (z : X × Y) : ℝ≥0∞ :=
  letI := d
  edist (Sum.inl z.1 : X ⊕ Y) (Sum.inr z.2)

/-- A metric on the disjoint union that extends the metrics of the two spaces. -/
structure IsJoinedMetric (d : MetricSpace (X ⊕ Y)) : Prop where
  /-- The inclusion of the first space preserves distances. -/
  isometry_inl : letI := d; Isometry (Sum.inl : X → X ⊕ Y)
  /-- The inclusion of the second space preserves distances. -/
  isometry_inr : letI := d; Isometry (Sum.inr : Y → X ⊕ Y)

/-- The **transportation distance** of two metric spaces with measures: the infimum of the `L^p`
norms of the distance between the two coordinates, over the metrics on the disjoint union that
extend both metrics and over the couplings of the measures. -/
def transportationDist (p : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (d : MetricSpace (X ⊕ Y)) (_ : IsJoinedMetric d) (π : Measure (X × Y))
    (_ : IsCoupling π μ ν), eLpNorm (crossDist d) p π

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] in
theorem continuous_distGap : Continuous fun q : (X × Y) × (X × Y) ↦ distGap q.1 q.2 := by
  unfold distGap
  fun_prop

theorem aestronglyMeasurable_distGap (ρ : Measure ((X × Y) × (X × Y))) :
    AEStronglyMeasurable (fun q : (X × Y) × (X × Y) ↦ distGap q.1 q.2) ρ :=
  continuous_distGap.aestronglyMeasurable

omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Y] [SecondCountableTopology Y] in
theorem gromovWassersteinDist_le (hπ : IsCoupling π μ ν) (p : ℝ≥0∞) :
    gromovWassersteinDist p μ ν ≤ couplingDistortion p π / 2 :=
  ENNReal.div_le_div_right (iInf₂_le π hπ) _

omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Y] [SecondCountableTopology Y] in
theorem gromovWassersteinDist_lt_iff {a : ℝ≥0∞} : gromovWassersteinDist p μ ν < a ↔
    ∃ π, IsCoupling π μ ν ∧ couplingDistortion p π / 2 < a := by
  rw [gromovWassersteinDist, ENNReal.iInf_div_of_ne (by simp) (by simp)]
  simp only [ENNReal.iInf_div_of_ne (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp), iInf_lt_iff, exists_prop]

omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Y] [SecondCountableTopology Y] in
theorem transportationDist_le {d : MetricSpace (X ⊕ Y)} (hd : IsJoinedMetric d)
    (hπ : IsCoupling π μ ν) (p : ℝ≥0∞) :
    transportationDist p μ ν ≤ eLpNorm (crossDist d) p π :=
  (iInf₂_le d hd).trans (iInf₂_le π hπ)

/-! ### A metric on isomorphism classes -/

private theorem gromovWassersteinDist_swap_le (p : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) : gromovWassersteinDist p ν μ ≤ gromovWassersteinDist p μ ν := by
  refine ENNReal.div_le_div_right (le_iInf₂ fun (π : Measure (X × Y)) hπ ↦ ?_) _
  have hswap : IsCoupling (π.map Prod.swap) ν μ := isCoupling_map_swap_iff.2 hπ
  refine (iInf₂_le (π.map Prod.swap) hswap).trans_eq ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h : MeasurePreserving Prod.swap π (π.map Prod.swap) := measurable_swap.measurePreserving _
  rw [couplingDistortion, ← eLpNorm_comp_measurePreserving (aestronglyMeasurable_distGap _)
    (h.prod h)]
  refine congrArg (eLpNorm · p (π.prod π)) (funext fun q ↦ ?_)
  exact edist_comm _ _

/-- The Gromov–Wasserstein distance is symmetric. -/
theorem gromovWassersteinDist_comm (p : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    gromovWassersteinDist p μ ν = gromovWassersteinDist p ν μ :=
  le_antisymm (gromovWassersteinDist_swap_le p ν μ) (gromovWassersteinDist_swap_le p μ ν)

/-- The triangle inequality for the Gromov–Wasserstein distance. -/
theorem gromovWassersteinDist_triangle [CompleteSpace Z] (hp : 1 ≤ p) (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure ν] (ρ : Measure Z) :
    gromovWassersteinDist p μ ρ ≤ gromovWassersteinDist p μ ν + gromovWassersteinDist p ν ρ := by
  unfold gromovWassersteinDist
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right (ENNReal.le_iInf₂_add_iInf₂ fun π hπ σ hσ ↦ ?_) _
  have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  obtain ⟨γ, hγπ, hγσ⟩ := Measure.exists_glue_of_standardBorel_right π σ (by
    rw [hπ.snd_eq, hσ.fst_eq])
  have h1 : MeasurePreserving (Prod.map id Prod.fst) γ π :=
    ⟨measurable_id.prodMap measurable_fst, hγπ⟩
  have h2 : MeasurePreserving Prod.snd γ σ := ⟨measurable_snd, hγσ⟩
  have : IsProbabilityMeasure γ :=
    ⟨(h2.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans measure_univ⟩
  have h3 : MeasurePreserving (Prod.map id Prod.snd) γ (γ.map (Prod.map id Prod.snd)) :=
    (measurable_id.prodMap measurable_snd).measurePreserving _
  have hcoup : IsCoupling (γ.map (Prod.map id Prod.snd)) μ ρ := by
    refine isCoupling_map_prodMk_of_measurePreserving (γ := γ) (f := fun w ↦ w.1)
      (g := fun w ↦ w.2.2) ?_ ?_
    · exact hπ.measurePreserving_fst.comp h1
    · exact hσ.measurePreserving_snd.comp h2
  refine (iInf₂_le (γ.map (Prod.map id Prod.snd)) hcoup).trans ?_
  rw [couplingDistortion, couplingDistortion, couplingDistortion,
    ← eLpNorm_comp_measurePreserving (aestronglyMeasurable_distGap _) (h1.prod h1),
    ← eLpNorm_comp_measurePreserving (aestronglyMeasurable_distGap _) (h2.prod h2),
    ← eLpNorm_comp_measurePreserving (aestronglyMeasurable_distGap _) (h3.prod h3)]
  refine le_trans (eLpNorm_mono_eNorm_ae ?_ (.of_forall fun q ↦ ?_)) (eLpNorm_add_le hp)
  · exact (aestronglyMeasurable_distGap _).comp_measurePreserving (h3.prod h3)
  · simp only [eNorm_eq_self, Pi.add_apply, Function.comp_apply]
    exact edist_triangle _ _ _

omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Y] [SecondCountableTopology Y] in
/-- The Gromov–Wasserstein distance increases with the exponent. -/
theorem gromovWassersteinDist_mono_exponent (hpq : p ≤ q) (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) : gromovWassersteinDist p μ ν ≤ gromovWassersteinDist q μ ν :=
  ENNReal.div_le_div_right (iInf₂_mono fun (π : Measure (X × Y)) hπ ↦
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    eLpNorm_le_eLpNorm_of_exponent_le hpq) _

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] in
private theorem edist_le_distGap_add (z z' : X × Y) :
    edist z.1 z'.1 ≤ distGap z z' + edist z.2 z'.2 := by
  rw [distGap, edist_dist z.1, edist_dist z.2, edist_dist (dist z.1 z'.1),
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (dist z.1 z'.1 - dist z.2 z'.2)])

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] in
private theorem edist_le_distGap_add' (z z' : X × Y) :
    edist z.2 z'.2 ≤ distGap z z' + edist z.1 z'.1 := by
  rw [distGap, edist_dist z.1, edist_dist z.2, edist_dist (dist z.1 z'.1),
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (dist z.1 z'.1 - dist z.2 z'.2)])

/-- The essential supremum of the difference of distances bounds it on the support of the
coupling. -/
theorem distGap_le_couplingDistortion_top [IsProbabilityMeasure π] {z z' : X × Y}
    (hz : z ∈ π.support) (hz' : z' ∈ π.support) : distGap z z' ≤ couplingDistortion ∞ π := by
  by_contra! hlt
  have hopen : IsOpen {q : (X × Y) × (X × Y) | couplingDistortion ∞ π < distGap q.1 q.2} :=
    isOpen_lt continuous_const continuous_distGap
  obtain ⟨U, V, hU, hV, hzU, hzV, hUV⟩ := isOpen_prod_iff.1 hopen z z' hlt
  have hnull : (π.prod π) {q | couplingDistortion ∞ π < distGap q.1 q.2} = 0 := by
    have h : ∀ᵐ q ∂π.prod π, ¬ couplingDistortion ∞ π < distGap q.1 q.2 := by
      rw [couplingDistortion, eLpNorm_exponent_top (aestronglyMeasurable_distGap _)]
      filter_upwards [ae_le_eLpNormEssSup (μ := π.prod π)
        (f := fun q : (X × Y) × (X × Y) ↦ distGap q.1 q.2)] with q hq
      simpa using hq
    simpa [ae_iff] using h
  have h0 := measure_mono_null hUV hnull
  rw [Measure.prod_prod, mul_eq_zero] at h0
  have hU' := (Measure.mem_support_iff_forall z).1 hz U (hU.mem_nhds hzU)
  have hV' := (Measure.mem_support_iff_forall z').1 hz' V (hV.mem_nhds hzV)
  rcases h0 with h0 | h0
  · exact hU'.ne' h0
  · exact hV'.ne' h0

omit [SecondCountableTopology Z] in
/-- The image of the support of a measure is dense in the support of its image. -/
theorem dense_image_support {W : Type*} [TopologicalSpace W] [HereditarilyLindelofSpace W]
    [MeasurableSpace W] {σ : Measure W} {ρ : Measure Z} [ρ.IsOpenPosMeasure] {g : W → Z}
    (hg : MeasurePreserving g σ ρ) : Dense (g '' σ.support) := by
  rw [dense_iff_closure_eq, ← compl_empty_iff]
  refine (isClosed_closure.isOpen_compl.measure_eq_zero_iff ρ).1 ?_
  rw [← hg.measure_preimage isClosed_closure.isOpen_compl.measurableSet.nullMeasurableSet]
  refine measure_mono_null (t := σ.supportᶜ) (fun w hw hw' ↦ ?_) σ.measure_compl_support
  exact hw (subset_closure (mem_image_of_mem g hw'))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] in
/-- A closed relation that preserves distances and has a dense domain relates every point. -/
private theorem exists_mem_of_dense [CompleteSpace Y] {R : Set (X × Y)} (hR : IsClosed R)
    (h : ∀ z ∈ R, ∀ z' ∈ R, dist z.2 z'.2 = dist z.1 z'.1) (hd : Dense (Prod.fst '' R)) (x : X) :
    ∃ y, (x, y) ∈ R := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hd x)
  choose z hz hzu using hu
  have hc : CauchySeq fun n ↦ (z n).2 := by
    have h1 : CauchySeq u := hlim.cauchySeq
    rw [Metric.cauchySeq_iff'] at h1 ⊢
    simpa only [h _ (hz _) _ (hz _), hzu] using h1
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, hR.mem_of_tendsto (b := atTop) (f := z) ?_ (.of_forall hz)⟩
  refine Prod.tendsto_iff _ _ |>.2 ⟨?_, hy⟩
  simpa only [hzu] using hlim

/-- If the distance of two probability measures on complete separable metric spaces is zero, then
some coupling preserves the distances. -/
private theorem exists_coupling_of_eq_zero [CompleteSpace X] [CompleteSpace Y] (hp : 1 ≤ p)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : gromovWassersteinDist p μ ν = 0) :
    ∃ π, IsCoupling π μ ν ∧ ∀ᵐ q ∂π.prod π, distGap q.1 q.2 = 0 := by
  -- Minimize the integral of a bounded function of the difference of distances.
  let g₀ : (X × Y) × (X × Y) → NNReal :=
    fun q ↦ min 1 (nndist (dist q.1.1 q.2.1) (dist q.1.2 q.2.2))
  have hg₀ (q) : (g₀ q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨(g₀ q).coe_nonneg, by
    exact_mod_cast min_le_left 1 (nndist (dist q.1.1 q.2.1) (dist q.1.2 q.2.2))⟩
  let g : BoundedContinuousFunction ((X × Y) × (X × Y)) NNReal :=
    BoundedContinuousFunction.mkOfBound ⟨g₀, by fun_prop⟩ 1 fun q q' ↦ by
      have h1 := hg₀ q
      have h2 := hg₀ q'
      rw [NNReal.dist_eq, abs_le]
      simp only [ContinuousMap.coe_mk]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hg (q : (X × Y) × (X × Y)) : (g q : ℝ≥0∞) = min 1 (distGap q.1 q.2) := by
    change ((g₀ q : NNReal) : ℝ≥0∞) = _
    rw [distGap, edist_nndist, ENNReal.coe_min, ENNReal.coe_one]
  let Φ : ProbabilityMeasure (X × Y) → ℝ≥0∞ := fun π ↦ ∫⁻ q, g q ∂(π.toMeasure.prod π.toMeasure)
  have hΦ : Continuous Φ := by
    have h1 : Continuous fun ρ : ProbabilityMeasure ((X × Y) × (X × Y)) ↦ ∫⁻ q, g q ∂ρ.toMeasure :=
      continuous_iff_continuousAt.2 fun ρ ↦
        ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 tendsto_id g
    exact h1.comp (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  let μ' : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let ν' : ProbabilityMeasure Y := ⟨ν, inferInstance⟩
  obtain ⟨π, hπ, hmin⟩ := (isCompact_setOfPred_isCoupling_of_polishSpace μ' ν').exists_isMinOn
    ⟨⟨μ.prod ν, inferInstance⟩, isCoupling_prod μ ν⟩ hΦ.continuousOn
  have hle : Φ π ≤ ⨅ (σ : Measure (X × Y)) (_ : IsCoupling σ μ ν), couplingDistortion p σ := by
    refine le_iInf₂ fun σ hσ ↦ ?_
    have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
    refine (hmin (show (⟨σ, inferInstance⟩ : ProbabilityMeasure (X × Y)) ∈ _ from hσ)).trans ?_
    calc ∫⁻ q, g q ∂(σ.prod σ) ≤ ∫⁻ q, distGap q.1 q.2 ∂(σ.prod σ) :=
          lintegral_mono fun q ↦ by rw [hg]; exact min_le_right _ _
      _ = eLpNorm (fun q : (X × Y) × (X × Y) ↦ distGap q.1 q.2) 1 (σ.prod σ) := by
          rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_distGap _)]
          rfl
      _ ≤ couplingDistortion p σ := eLpNorm_le_eLpNorm_of_exponent_le hp
  have h0 : (⨅ (σ : Measure (X × Y)) (_ : IsCoupling σ μ ν), couplingDistortion p σ) = 0 := by
    simpa [gromovWassersteinDist, ENNReal.div_eq_zero_iff] using h
  rw [h0, nonpos_iff_eq_zero] at hle
  refine ⟨π.toMeasure, hπ, ?_⟩
  have h1 := (lintegral_eq_zero_iff (by fun_prop)).1 hle
  filter_upwards [h1] with q hq
  rw [hg] at hq
  simpa using hq

/-- The Gromov–Wasserstein distance of two probability measures of full support on complete
separable metric spaces is zero if and only if some isometry of the spaces maps one measure to the
other. -/
theorem gromovWassersteinDist_eq_zero_iff [CompleteSpace X] [CompleteSpace Y] (hp : 1 ≤ p)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] :
    gromovWassersteinDist p μ ν = 0 ↔ ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν := by
  constructor
  · intro h
    obtain ⟨π, hπ, heq⟩ := exists_coupling_of_eq_zero hp h
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have h0 : couplingDistortion ∞ π = 0 := by
      exact eLpNorm_eq_zero_of_ae_zero heq
    have hR (z) (hz : z ∈ π.support) (z') (hz' : z' ∈ π.support) :
        dist z.2 z'.2 = dist z.1 z'.1 := by
      have h1 := distGap_le_couplingDistortion_top hz hz'
      rw [h0, nonpos_iff_eq_zero, distGap, edist_eq_zero] at h1
      exact h1.symm
    have hf := exists_mem_of_dense π.isClosed_support hR
      (dense_image_support hπ.measurePreserving_fst)
    have hg := exists_mem_of_dense (R := Prod.swap ⁻¹' π.support)
      (π.isClosed_support.preimage continuous_swap) (fun z hz z' hz' ↦ (hR _ hz _ hz').symm) (by
        convert dense_image_support hπ.measurePreserving_snd using 1
        rw [← image_swap_eq_preimage_swap, image_image]
        rfl)
    choose f hf using hf
    choose g hg using hg
    have hfi : Isometry f := Isometry.of_dist_eq fun x x' ↦ hR _ (hf x) _ (hf x')
    let e : X ≃ᵢ Y := IsometryEquiv.mk' f g (fun y ↦ by
      have h1 := hR _ (hf (g y)) _ (hg y)
      simpa using h1) hfi
    refine ⟨e, hfi.continuous.measurable, ?_⟩
    have he : Measurable e := hfi.continuous.measurable
    rw [← hπ.measurePreserving_fst.map_eq, Measure.map_map he measurable_fst,
      ← hπ.measurePreserving_snd.map_eq]
    refine Measure.map_congr ?_
    filter_upwards [π.support_mem_ae] with z hz
    have h1 := hR _ (hf z.1) _ hz
    rw [dist_self, dist_eq_zero] at h1
    exact h1
  · rintro ⟨e, he⟩
    have hm : MeasurePreserving (fun x ↦ (x, e x)) μ (μ.map fun x ↦ (x, e x)) :=
      (measurable_id.prodMk he.measurable).measurePreserving _
    have hc : IsCoupling (μ.map fun x ↦ (x, e x)) μ ν :=
      isCoupling_map_prodMk_of_measurePreserving (.id μ) he
    refine nonpos_iff_eq_zero.1 ((gromovWassersteinDist_le hc p).trans_eq ?_)
    rw [couplingDistortion, ← eLpNorm_comp_measurePreserving (aestronglyMeasurable_distGap _)
      (hm.prod hm), ENNReal.div_eq_zero_iff]
    refine .inl (eLpNorm_eq_zero_of_ae_zero (.of_forall fun q ↦ ?_))
    simp [distGap, e.isometry.dist_eq]

/-! ### Comparison with the transportation distance and the Gromov–Hausdorff distance -/

/-- A function on pairs of points that controls the differences of distances bounds the
Gromov–Wasserstein distance. -/
private theorem gromovWassersteinDist_le_eLpNorm (hp : 1 ≤ p) [IsProbabilityMeasure μ]
    (hπ : IsCoupling π μ ν) {c : X × Y → ℝ≥0∞} (hc : AEStronglyMeasurable c π)
    (h : ∀ z z', distGap z z' ≤ c z + c z') : gromovWassersteinDist p μ ν ≤ eLpNorm c p π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine (gromovWassersteinDist_le hπ p).trans (ENNReal.div_le_of_le_mul' ?_)
  have h1 : eLpNorm (fun q : (X × Y) × (X × Y) ↦ c q.1) p (π.prod π) = eLpNorm c p π :=
    eLpNorm_comp_measurePreserving hc measurePreserving_fst
  have h2 : eLpNorm (fun q : (X × Y) × (X × Y) ↦ c q.2) p (π.prod π) = eLpNorm c p π :=
    eLpNorm_comp_measurePreserving hc measurePreserving_snd
  rw [couplingDistortion, two_mul]
  nth_rewrite 1 [← h1]
  rw [← h2]
  exact le_trans (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_distGap _)
    (.of_forall fun q ↦ h q.1 q.2)) (eLpNorm_add_le hp)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] in
private theorem distGap_le_add {W : Type*} [PseudoMetricSpace W] {f : X → W} {g : Y → W}
    (hf : Isometry f) (hg : Isometry g) (z z' : X × Y) :
    distGap z z' ≤ edist (f z.1) (g z.2) + edist (f z'.1) (g z'.2) := by
  rw [distGap, edist_dist, edist_dist (f z.1), edist_dist (f z'.1),
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg, Real.dist_eq, ← hf.dist_eq z.1, ← hg.dist_eq z.2]
  have h1 := dist_triangle4 (f z.1) (g z.2) (g z'.2) (f z'.1)
  have h2 := dist_triangle4 (g z.2) (f z.1) (f z'.1) (g z'.2)
  rw [dist_comm (g z'.2)] at h1
  rw [dist_comm (g z.2) (f z.1)] at h2
  exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)

omit [SecondCountableTopology X] in
private theorem aestronglyMeasurable_edist {W : Type*} [PseudoMetricSpace W] {f : X → W}
    {g : Y → W} (hf : Isometry f) (hg : Isometry g) (π : Measure (X × Y)) :
    AEStronglyMeasurable (fun z : X × Y ↦ edist (f z.1) (g z.2)) π :=
  ((hf.continuous.comp continuous_fst).edist
    (hg.continuous.comp continuous_snd)).aestronglyMeasurable

omit [SecondCountableTopology X] in
theorem IsJoinedMetric.aestronglyMeasurable_crossDist {d : MetricSpace (X ⊕ Y)}
    (hd : IsJoinedMetric d) (π : Measure (X × Y)) : AEStronglyMeasurable (crossDist d) π :=
  let := d
  aestronglyMeasurable_edist hd.isometry_inl hd.isometry_inr π

/-- The Gromov–Wasserstein distance is at most the transportation distance. -/
theorem gromovWassersteinDist_le_transportationDist (hp : 1 ≤ p) (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) :
    gromovWassersteinDist p μ ν ≤ transportationDist p μ ν :=
  le_iInf₂ fun d hd ↦ le_iInf₂ fun π hπ ↦ gromovWassersteinDist_le_eLpNorm hp hπ
    (hd.aestronglyMeasurable_crossDist π)
    (let := d; distGap_le_add hd.isometry_inl hd.isometry_inr)

/-- For two probability measures on one metric space the Gromov–Wasserstein distance is at most the
Wasserstein distance. -/
theorem gromovWassersteinDist_le_wassersteinEDist (hp : 1 ≤ p) (μ μ' : Measure X)
    [IsProbabilityMeasure μ] : gromovWassersteinDist p μ μ' ≤ wassersteinEDist p μ μ' :=
  le_wassersteinEDist fun _ hπ ↦ gromovWassersteinDist_le_eLpNorm hp hπ
    (aestronglyMeasurable_edist isometry_id isometry_id _) (distGap_le_add isometry_id isometry_id)

/-- The Gromov–Wasserstein distance of probability measures on compact spaces is finite. -/
theorem gromovWassersteinDist_ne_top [CompactSpace X] [CompactSpace Y] (p : ℝ≥0∞) (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν] :
    gromovWassersteinDist p μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ ((gromovWassersteinDist_mono_exponent le_top μ ν).trans
    (gromovWassersteinDist_le (isCoupling_prod μ ν) ∞))
  refine ENNReal.div_ne_top (ne_top_of_le_ne_top (b := ENNReal.ofReal (diam (univ : Set X) +
    diam (univ : Set Y))) ENNReal.ofReal_ne_top ?_) (by simp)
  rw [couplingDistortion, eLpNorm_exponent_top (aestronglyMeasurable_distGap _)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun q ↦ ?_)
  rw [eNorm_eq_self, distGap, edist_dist, Real.dist_eq]
  have h1 := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ q.1.1) (mem_univ q.2.1)
  have h2 := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ q.1.2) (mem_univ q.2.2)
  have h3 : 0 ≤ dist q.1.1 q.2.1 := dist_nonneg
  have h4 : 0 ≤ dist q.1.2 q.2.2 := dist_nonneg
  exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The support of a coupling of measures of full support on compact spaces is a
correspondence. -/
theorem isCorrespondence_support [CompactSpace X] [CompactSpace Y] [μ.IsOpenPosMeasure]
    [ν.IsOpenPosMeasure] (hπ : IsCoupling π μ ν) : IsCorrespondence π.support := by
  have h : IsCompact π.support := π.isClosed_support.isCompact
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have h1 := (dense_image_support hπ.measurePreserving_fst).closure_eq
    rw [(h.image continuous_fst).isClosed.closure_eq] at h1
    obtain ⟨z, hz, rfl⟩ := h1.ge (mem_univ x)
    exact ⟨z.2, hz⟩
  · have h1 := (dense_image_support hπ.measurePreserving_snd).closure_eq
    rw [(h.image continuous_snd).isClosed.closure_eq] at h1
    obtain ⟨z, hz, rfl⟩ := h1.ge (mem_univ y)
    exact ⟨z.1, hz⟩

/-- The Gromov–Hausdorff distance of compact spaces is at most the Gromov–Wasserstein distance with
exponent `∞` of probability measures of full support. -/
theorem correspondenceEGHDist_le_gromovWassersteinDist_top [CompactSpace X] [CompactSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (ν : Measure Y)
    [ν.IsOpenPosMeasure] : correspondenceEGHDist X Y ≤ gromovWassersteinDist ∞ μ ν := by
  refine ENNReal.div_le_div_right (le_iInf₂ fun (π : Measure (X × Y)) hπ ↦ ?_) _
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact (iInf₂_le _ (isCorrespondence_support hπ)).trans (edistortion_le_iff.2 fun z hz z' hz' ↦
    distGap_le_couplingDistortion_top hz hz')

/-- The Gromov–Hausdorff distance of nonempty compact spaces is at most the Gromov–Wasserstein
distance with exponent `∞` of probability measures of full support. -/
theorem ghDist_le_gromovWassersteinDist_top [CompactSpace X] [Nonempty X] [CompactSpace Y]
    [Nonempty Y] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (ν : Measure Y)
    [ν.IsOpenPosMeasure] :
    ENNReal.ofReal (GromovHausdorff.ghDist X Y) ≤ gromovWassersteinDist ∞ μ ν :=
  (GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist X Y).ge.trans
    (correspondenceEGHDist_le_gromovWassersteinDist_top μ ν)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] in
/-- A family of pairs of points with distances that differ by at most `2 * η` gives a common metric
in which the points of each pair have distance at most `η`. -/
theorem exists_isJoinedMetric {ι : Type*} [Nonempty ι] (z : ι → X × Y) {η : ℝ} (hη : 0 < η)
    (h : ∀ i j, distGap (z i) (z j) ≤ ENNReal.ofReal (2 * η)) :
    ∃ d : MetricSpace (X ⊕ Y), IsJoinedMetric d ∧ ∀ w i,
      crossDist d w ≤ edist w.1 (z i).1 + edist w.2 (z i).2 + ENNReal.ofReal η := by
  let d := glueMetricApprox (fun i ↦ (z i).1) (fun i ↦ (z i).2) η hη fun i j ↦ by
    have h1 := h i j
    rwa [distGap, edist_le_ofReal (by positivity), Real.dist_eq] at h1
  refine ⟨d, ⟨?_, ?_⟩, fun w i ↦ ?_⟩
  · let := d
    exact Isometry.of_dist_eq fun _ _ ↦ rfl
  · let := d
    exact Isometry.of_dist_eq fun _ _ ↦ rfl
  · let := d
    change edist (Sum.inl w.1 : X ⊕ Y) (Sum.inr w.2) ≤ _
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (by positivity) hη.le]
    refine ENNReal.ofReal_le_ofReal (add_le_add_left (ciInf_le ⟨0, ?_⟩ i) _)
    exact forall_mem_range.2 fun _ ↦ by positivity

/-- For the exponent `∞` the transportation distance and the Gromov–Wasserstein distance agree. -/
theorem transportationDist_top_eq (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) :
    transportationDist ∞ μ ν = gromovWassersteinDist ∞ μ ν := by
  refine le_antisymm ?_ (gromovWassersteinDist_le_transportationDist le_top μ ν)
  rw [gromovWassersteinDist, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  refine le_iInf₂ fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  rw [← ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  rcases eq_or_ne (couplingDistortion ∞ π) ∞ with htop | htop
  · simp [htop, ENNReal.top_div]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hη : 0 < (couplingDistortion ∞ π).toReal / 2 + ε := by positivity
  have : Nonempty π.support :=
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero π)).to_subtype
  obtain ⟨d, hd, hle⟩ := exists_isJoinedMetric (fun i : π.support ↦ (i : X × Y)) hη fun i j ↦ by
    refine (distGap_le_couplingDistortion_top i.2 j.2).trans ?_
    refine (ENNReal.ofReal_toReal htop).ge.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [ε.coe_nonneg]
  refine (transportationDist_le hd hπ ∞).trans ?_
  rw [eLpNorm_exponent_top (hd.aestronglyMeasurable_crossDist π)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [π.support_mem_ae] with z hz
  refine (hle z ⟨z, hz⟩).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) ε.coe_nonneg, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_toReal htop]
  simp

/-! ### Both distances give the same topology -/

/-- Markov's inequality for a function with a small norm. -/
private theorem measure_ge_le {W : Type*} [MeasurableSpace W] {σ : Measure W} {h : W → ℝ≥0∞}
    (hh : AEMeasurable h σ) {P : ℝ} (hP : 1 ≤ P) {a k : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞)
    (hk : k ≤ 1) (hint : ∫⁻ w, h w ^ P ∂σ ≤ (a * k) ^ P) : σ {w | a ≤ h w} ≤ k := by
  have hP0 : 0 < P := by linarith
  have h1 := mul_meas_ge_le_lintegral₀ (hh.pow_const P) (a ^ P)
  simp only [ENNReal.rpow_le_rpow_iff hP0] at h1
  have h2 : a ^ P * σ {w | a ≤ h w} ≤ a ^ P * k := by
    refine h1.trans (hint.trans ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
    gcongr
    exact ENNReal.rpow_le_self_of_le_one hk hP
  exact (ENNReal.mul_le_mul_iff_right (by simp [ha0, ha])
    (ENNReal.rpow_ne_top_of_nonneg hP0.le ha)).1 h2

/-- For a probability measure on a compact metric space, a small Gromov–Wasserstein distance forces
a small transportation distance. -/
theorem exists_transportationDist_lt [CompactSpace X] (hp : 1 ≤ p) (hp' : p ≠ ∞) (μ : Measure X)
    [IsProbabilityMeasure μ] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ (Y : Type*) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      [SecondCountableTopology Y] (ν : Measure Y), gromovWassersteinDist p μ ν < ρ →
        transportationDist p μ ν < ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  -- The mesh of a finite cover by balls.
  obtain ⟨δ', hδ', hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (ENNReal.div_pos hε.ne' (by simp : (8 : ℝ≥0∞) ≠ ∞))
  obtain ⟨δ, hδ, hδ8⟩ : ∃ δ : ℝ, 0 < δ ∧ 8 * ENNReal.ofReal δ < ε := by
    refine ⟨δ', by exact_mod_cast hδ', ?_⟩
    rw [ENNReal.ofReal_coe_nnreal, mul_comm]
    exact ENNReal.mul_lt_of_lt_div hδε
  have hδ0 : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  classical
  let T : Finset X := htf.toFinset.filter fun c ↦ μ (ball c δ) ≠ 0
  -- A number below all positive measures of these balls.
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ≥0∞, 0 < m ∧ m ≤ 1 ∧ ∀ c ∈ T, m ≤ μ (ball c δ) := by
    refine ⟨min 1 (T.inf fun c ↦ μ (ball c δ)), lt_min (by simp) ?_, min_le_left _ _,
      fun c hc ↦ (min_le_right _ _).trans (Finset.inf_le hc)⟩
    refine (Finset.lt_inf_iff (by simp)).2 fun c hc ↦ ?_
    exact pos_iff_ne_zero.2 (Finset.mem_filter.1 hc).2
  let k : ℝ≥0∞ := min (T.card + 1 : ℝ≥0∞)⁻¹ (m / 4)
  have hk0 : k ≠ 0 := (lt_min (by simp [ENNReal.inv_pos]) (ENNReal.div_pos hm0.ne' (by simp))).ne'
  have hk1 : k ≤ 1 := (min_le_left _ _).trans (ENNReal.inv_le_one.2 (by simp))
  have hkT : ENNReal.ofReal δ * k ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (by simp) hk1)
  have hkm : k + k < m := by
    have h1 : k + k ≤ m / 4 + m / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
    refine h1.trans_lt ?_
    have h2 : m ≠ ∞ := ne_top_of_le_ne_top (by simp) hm1
    rw [← ENNReal.add_div]
    refine ENNReal.div_lt_of_lt_mul ?_
    have h3 : m + m < m * 4 := by
      calc m + m < m + m + m := ENNReal.lt_add_right (by simp [h2]) hm0.ne'
        _ ≤ m * 4 := by
          have : m * 4 = m + m + m + m := by ring
          rw [this]
          exact le_self_add
    exact h3
  have hkm' : k < m := le_self_add.trans_lt hkm
  let τ : ℝ≥0∞ := ENNReal.ofReal δ * k
  have hτ0 : τ ≠ 0 := mul_ne_zero hδ0 hk0
  refine ⟨τ * k / 2, ENNReal.div_pos (mul_ne_zero hτ0 hk0) (by simp), ?_⟩
  intro Y _ _ _ _ ν hν
  obtain ⟨π, hπ, hdis⟩ : ∃ π, IsCoupling π μ ν ∧ couplingDistortion p π < τ * k := by
    obtain ⟨π, hπ, h1⟩ := gromovWassersteinDist_lt_iff.1 hν
    exact ⟨π, hπ, (ENNReal.div_lt_div_iff_left (by simp) (by simp)).1 h1⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  -- The norm of the differences of the distances from one pair of points.
  let G : X × Y → ℝ≥0∞ := fun z ↦ eLpNorm (distGap z) p π
  have hsec (z : X × Y) : Measurable (distGap z) :=
    (continuous_distGap.comp (Continuous.prodMk_right z)).measurable
  have hG (z : X × Y) : ∫⁻ z', distGap z z' ^ p.toReal ∂π = G z ^ p.toReal := by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' (hsec z).aestronglyMeasurable (μ := π)
    simp only [G, h1, eNorm_eq_self]
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]
  have hmeasF : Measurable fun q : (X × Y) × (X × Y) ↦ distGap q.1 q.2 ^ p.toReal :=
    continuous_distGap.measurable.pow_const _
  have hGm : AEMeasurable G π := by
    have h1 : G = fun z ↦ (∫⁻ z', distGap z z' ^ p.toReal ∂π) ^ (1 / p.toReal) := by
      funext z
      rw [hG, ← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]
    rw [h1]
    exact (hmeasF.lintegral_prod_right'.pow_const _).aemeasurable
  have hbad : π {z | τ ≤ G z} ≤ k := by
    refine measure_ge_le hGm hP hτ0 hkT hk1 ?_
    simp only [← hG]
    rw [← lintegral_prod _ hmeasF.aemeasurable]
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'
      (aestronglyMeasurable_distGap (π.prod π))
    change couplingDistortion p π = _ at h1
    simp only [eNorm_eq_self] at h1
    calc _ = couplingDistortion p π ^ p.toReal := by
          rw [h1, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow hdis.le (by linarith)
  have hball (c : X) (hc : c ∈ T) : m ≤ π {z | z.1 ∈ ball c δ} := by
    have h1 := hπ.measurePreserving_fst.measure_preimage
      (measurableSet_ball (x := c) (ε := δ)).nullMeasurableSet
    exact (hm c hc).trans h1.ge
  -- A pair of points over every ball for which this norm is small.
  have hex (c : T) : ∃ z : X × Y, z.1 ∈ ball (c : X) δ ∧ G z < τ := by
    by_contra! h
    exact absurd ((hball c c.2).trans ((measure_mono fun z hz ↦ h z hz).trans hbad)) (not_le.2 hkm')
  choose z hzc hzG using hex
  have hbad' (c : T) : π {w | ENNReal.ofReal δ ≤ distGap (z c) w} ≤ k := by
    refine measure_ge_le (hsec _).aemeasurable hP hδ0 (by simp) hk1 ?_
    rw [hG]
    exact ENNReal.rpow_le_rpow (hzG c).le (by linarith)
  -- The distances between the chosen points nearly agree.
  have hgap (c c' : T) : distGap (z c) (z c') ≤ ENNReal.ofReal (2 * (3 * δ)) := by
    obtain ⟨w, hw, h1, h2⟩ : ∃ w : X × Y, w.1 ∈ ball (c' : X) δ ∧
        distGap (z c) w < ENNReal.ofReal δ ∧ distGap (z c') w < ENNReal.ofReal δ := by
      by_contra! h
      have h1 : {w : X × Y | w.1 ∈ ball (c' : X) δ} ⊆ {w | ENNReal.ofReal δ ≤ distGap (z c) w} ∪
          {w | ENNReal.ofReal δ ≤ distGap (z c') w} := by
        intro w hw
        by_cases h2 : ENNReal.ofReal δ ≤ distGap (z c) w
        · exact .inl h2
        · exact .inr (h w hw (not_le.1 h2))
      exact absurd ((hball c' c'.2).trans ((measure_mono h1).trans
        ((measure_union_le _ _).trans (add_le_add (hbad' c) (hbad' c'))))) (not_le.2 hkm)
    rw [distGap, edist_lt_ofReal, Real.dist_eq, abs_lt] at h1 h2
    have h3 := mem_ball.1 hw
    have h4 := mem_ball.1 (hzc c')
    have h5 := dist_triangle_right (z c').1 w.1 c'
    have h6 := dist_triangle (z c).1 (z c').1 w.1
    have h7 := dist_triangle_right (z c).1 (z c').1 w.1
    have h8 := dist_triangle (z c).2 (z c').2 w.2
    have h9 := dist_triangle_right (z c).2 (z c').2 w.2
    rw [distGap, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)
  -- Almost every point lies in one of the balls of positive measure.
  have hcov : ∀ᵐ w ∂π, ∃ c ∈ T, w.1 ∈ ball c δ := by
    have h1 : ∀ᵐ x ∂μ, ∀ c ∈ htf.toFinset, μ (ball c δ) = 0 → x ∉ ball c δ := by
      rw [Finset.eventually_all]
      intro c _
      by_cases h0 : μ (ball c δ) = 0
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _ using hx
      · exact .of_forall fun x h ↦ absurd h h0
    filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae h1] with w hw
    obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.1 (ht (mem_univ w.1))
    have hc' := htf.mem_toFinset.2 hc
    exact ⟨c, Finset.mem_filter.2 ⟨hc', fun h0 ↦ hw c hc' h0 hwc⟩, hwc⟩
  have : Nonempty T := by
    obtain ⟨w, c, hc, -⟩ := hcov.exists
    exact ⟨⟨c, hc⟩⟩
  obtain ⟨d, hd, hle⟩ := exists_isJoinedMetric z (by positivity) hgap
  refine (transportationDist_le hd hπ p).trans_lt (lt_of_le_of_lt ?_ hδ8)
  calc eLpNorm (crossDist d) p π
      ≤ eLpNorm ((fun _ ↦ 7 * ENNReal.ofReal δ) + ∑ c : T, distGap (z c)) p π := by
        refine eLpNorm_mono_eNorm_ae (hd.aestronglyMeasurable_crossDist π) ?_
        filter_upwards [hcov] with w ⟨c, hc, hwc⟩
        simp only [eNorm_eq_self, Pi.add_apply, Finset.sum_apply]
        refine (hle w ⟨c, hc⟩).trans ?_
        have h1 : edist w.1 (z ⟨c, hc⟩).1 ≤ 2 * ENNReal.ofReal δ := by
          rw [two_mul]
          refine (edist_triangle_right _ _ c).trans (add_le_add ?_ ?_)
          · exact (edist_lt_ofReal.2 (mem_ball.1 hwc)).le
          · exact (edist_lt_ofReal.2 (mem_ball.1 (hzc ⟨c, hc⟩))).le
        have h2 : edist w.2 (z ⟨c, hc⟩).2 ≤ distGap (z ⟨c, hc⟩) w + 2 * ENNReal.ofReal δ :=
          (edist_comm _ _).trans_le ((edist_le_distGap_add' _ _).trans (by
            gcongr
            rwa [edist_comm]))
        have h3 : ENNReal.ofReal (3 * δ) = 3 * ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        calc _ ≤ 2 * ENNReal.ofReal δ + (distGap (z ⟨c, hc⟩) w + 2 * ENNReal.ofReal δ) +
                3 * ENNReal.ofReal δ := by
              rw [h3]
              gcongr
          _ = 7 * ENNReal.ofReal δ + distGap (z ⟨c, hc⟩) w := by ring
          _ ≤ _ := by
              gcongr
              exact Finset.single_le_sum (f := fun c : T ↦ distGap (z c) w) (by simp)
                (Finset.mem_univ _)
    _ ≤ 7 * ENNReal.ofReal δ + ∑ c : T, G (z c) := by
        refine (eLpNorm_add_le hp).trans (add_le_add ?_ (eLpNorm_sum_le hp))
        rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero π)]
        simp
    _ ≤ 7 * ENNReal.ofReal δ + ENNReal.ofReal δ := by
        gcongr
        calc ∑ c : T, G (z c) ≤ ∑ _c : T, τ := Finset.sum_le_sum fun c _ ↦ (hzG c).le
          _ = ENNReal.ofReal δ * (T.card * k) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, τ]
              ring
          _ ≤ ENNReal.ofReal δ * 1 := by
              gcongr
              calc (T.card : ℝ≥0∞) * k ≤ (T.card + 1) * (T.card + 1 : ℝ≥0∞)⁻¹ := by
                    gcongr
                    · exact le_self_add
                    · exact min_le_left _ _
                _ ≤ 1 := ENNReal.mul_inv_le_one _
          _ = _ := mul_one _
    _ = 8 * ENNReal.ofReal δ := by ring

/-- For `1 ≤ p < ∞`, probability measures converge to a probability measure on a compact metric
space for the Gromov–Wasserstein distance if and only if they converge for the transportation
distance. -/
theorem tendsto_gromovWassersteinDist_iff [CompactSpace X] (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι} {Y : ι → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] (ν : ∀ i, Measure (Y i)) :
    Tendsto (fun i ↦ gromovWassersteinDist p μ (ν i)) l (𝓝 0) ↔
      Tendsto (fun i ↦ transportationDist p μ (ν i)) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) fun i ↦ gromovWassersteinDist_le_transportationDist hp μ (ν i)⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨ρ, hρ, hlt⟩ := exists_transportationDist_lt hp hp' μ hε
  filter_upwards [h.eventually_lt_const hρ] with i hi using (hlt (Y i) (ν i) hi).le

end TopComb
