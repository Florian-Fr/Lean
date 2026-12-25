module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.MetricSpace.Kuratowski
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

@[expose] public section

/-!
# Kantorovich–Rubinstein duality for tight measures on arbitrary metric spaces

For tight probability measures `μ` and `ν` with finite first moment on a metric space `X`, which
need be neither separable nor complete, the Wasserstein distance `W₁(μ, ν)` is the supremum of
`∫ f dμ - ∫ f dν` over the 1-Lipschitz functions `f` (`wassersteinEDist_one_eq_iSup_of_isTight`).
The supremum is attained by a 1-Lipschitz function (`exists_lipschitzWith_wassersteinEDist_one_eq`)
and the infimum in the definition of `W₁` by a coupling
(`exists_isCoupling_eLpNorm_eq_wassersteinEDist_one`).

Both measures are carried by a σ-compact subset `S` of `X`. The space `S` is isometric to a Borel
subset of its completion, which is Polish, so that the duality theorem of `TauCeti` for standard
Borel spaces applies to `S`; Lipschitz functions extend from `S` to `X`.

For the discrete metric the corresponding statement is Dobrushin's formula: on every measurable
space with measurable diagonal the least probability of `x ≠ y` for a coupling of `μ` and `ν` is
`sup_A (μ A - ν A)`, half the total variation distance (`isLeast_measure_ne_coupling`).

Reference: D. A. Edwards, *On the Kantorovich–Rubinstein theorem*, Expo. Math. 29 (2011), 387–398.
-/

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal NNReal

namespace TopComb

/-- A σ-compact metric space with its Borel σ-algebra is standard Borel. -/
theorem standardBorelSpace_of_sigmaCompactSpace (Y : Type*) [MetricSpace Y] [SigmaCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : StandardBorelSpace Y := by
  have : SecondCountableTopology Y := EMetric.secondCountable_of_sigmaCompact Y
  let C := UniformSpace.Completion Y
  let : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  have : SecondCountableTopology C := UniformSpace.secondCountable_of_separable C
  have : PolishSpace C := inferInstance
  have hemb : IsEmbedding ((↑) : Y → C) := UniformSpace.Completion.coe_isometry.isEmbedding
  have hrange : MeasurableSet (range ((↑) : Y → C)) := by
    have h1 : IsSigmaCompact (range ((↑) : Y → C)) := isSigmaCompact_range hemb.continuous
    obtain ⟨K, hK, hKr⟩ := h1
    rw [← hKr]
    exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  have hme : MeasurableEmbedding ((↑) : Y → C) := hemb.measurableEmbedding hrange
  let e : Y ≃ᵐ range ((↑) : Y → C) := hme.equivRange
  obtain ⟨τ, hτ, hτp⟩ := hrange.standardBorel.polish
  refine ⟨TopologicalSpace.induced e τ, @BorelSpace.mk _ (TopologicalSpace.induced e τ) _ ?_,
    @Equiv.polishSpace_induced _ _ τ hτp e.toEquiv⟩
  exact (e.measurableEmbedding.comap_eq.symm.trans
    (congrArg (MeasurableSpace.comap e) hτ.measurable_eq)).trans (@borel_comap _ _ e τ).symm

/-- A finite measure on a σ-compact metric space is tight. -/
theorem isTightMeasureSet_of_sigmaCompactSpace {Y : Type*} [MetricSpace Y] [SigmaCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] :
    IsTightMeasureSet {μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have h1 : Tendsto (fun n => μ (compactCovering Y n)ᶜ) atTop
      (𝓝 (μ (⋂ n, (compactCovering Y n)ᶜ))) :=
    tendsto_measure_iInter_atTop
      (fun n => (isCompact_compactCovering Y n).isClosed.measurableSet.compl.nullMeasurableSet)
      (fun m n h => compl_subset_compl.2 (compactCovering_subset Y h)) ⟨0, measure_ne_top _ _⟩
  rw [← compl_iUnion, iUnion_compactCovering, compl_univ, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, isCompact_compactCovering Y n, fun ρ hρ => by
    rw [mem_singleton_iff.1 hρ]
    exact hn.le⟩

section Tight

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}

/-- Two tight measures are carried by a common σ-compact Borel set. -/
theorem exists_isSigmaCompact_measure_compl_eq_zero (hμ : IsTightMeasureSet {μ})
    (hν : IsTightMeasureSet {ν}) :
    ∃ S : Set X, IsSigmaCompact S ∧ MeasurableSet S ∧ μ Sᶜ = 0 ∧ ν Sᶜ = 0 := by
  have h := hμ.union hν
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h
  choose K hK hKle using fun n : ℕ => h ((n : ℝ≥0∞) + 1)⁻¹ (by simp)
  have hzero : ∀ ρ : Measure X, ρ ∈ ({μ} ∪ {ν} : Set (Measure X)) → ρ (⋃ n, K n)ᶜ = 0 := by
    intro ρ hρ
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp
    exact le_antisymm (ge_of_tendsto' h1 fun n =>
      (measure_mono (compl_subset_compl.2 (subset_iUnion K n))).trans (hKle n ρ hρ)) zero_le
  exact ⟨⋃ n, K n, isSigmaCompact_iUnion_of_isCompact K hK,
    MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet, hzero μ (Or.inl rfl),
    hzero ν (Or.inr rfl)⟩

/-- On a separable metric space the supremum in the Kantorovich–Rubinstein formula is attained. -/
theorem exists_lipschitzWith_integral_sub_eq_iSup [SecondCountableTopology X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : HasFiniteMoment 1 μ)
    (hν : HasFiniteMoment 1 ν) : ∃ f : X → ℝ, LipschitzWith 1 f ∧
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) =
        ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  have : Nonempty X := μ.nonempty_of_neZero
  let x₀ : X := Classical.arbitrary X
  let L := {f : X → ℝ // LipschitzWith 1 f}
  let V : L → ℝ≥0∞ := fun f => ENNReal.ofReal (∫ x, f.1 x ∂μ - ∫ x, f.1 x ∂ν)
  have : Nonempty L := ⟨⟨fun _ => 0, LipschitzWith.const' 0⟩⟩
  obtain ⟨u, -, hu, huV⟩ := exists_seq_tendsto_sSup (range_nonempty V) (OrderTop.bddAbove _)
  choose F hFu using huV
  have hF : Tendsto (fun n => V (F n)) atTop (𝓝 (⨆ f, V f)) := by
    simp_rw [hFu]
    exact hu
  -- normalization at `x₀`
  let g : ℕ → X → ℝ := fun n x => (F n).1 x - (F n).1 x₀
  have hg : ∀ n x y, |g n x - g n y| ≤ dist x y := fun n x y => by
    have := (F n).2.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    simpa [g] using this
  have hgl : ∀ n, LipschitzWith 1 (g n) := fun n => LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact hg n x y
  have hg0 : ∀ n x, |g n x| ≤ dist x x₀ := fun n x => by
    have := hg n x x₀
    simpa [g] using this
  have hgV : ∀ n, ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, g n x ∂ν) = V (F n) := fun n => by
    simp only [g, V]
    rw [integral_sub (hμ.integrable_of_lipschitzWith (F n).2) (integrable_const _),
      integral_sub (hν.integrable_of_lipschitzWith (F n).2) (integrable_const _)]
    simp
  -- a subsequence converging on a dense sequence
  let D : ℕ → X := TopologicalSpace.denseSeq X
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq X
  have hK : IsCompact (univ.pi fun k => Icc (-dist (D k) x₀) (dist (D k) x₀) : Set (ℕ → ℝ)) :=
    isCompact_univ_pi fun k => isCompact_Icc
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq (x := fun n k => g n (D k)) fun n k _ =>
    abs_le.1 (hg0 n (D k))
  rw [tendsto_pi_nhds] at ha
  have hcau : ∀ x, ∃ l, Tendsto (fun n => g (φ n) x) atTop (𝓝 l) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨k, hk⟩ := hD.exists_dist_lt x (show 0 < ε / 4 by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (ha k).cauchySeq (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hg (φ n) x (D k)
    have h3 := hg (φ N) x (D k)
    simp only [Function.comp_apply] at h1
    rw [Real.dist_eq] at h1 ⊢
    rw [abs_lt] at h1 ⊢
    rw [abs_le] at h2 h3
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h1.1, h1.2]
  choose f hf using hcau
  have hfl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact le_of_tendsto (((hf x).sub (hf y)).abs) (Eventually.of_forall fun n => hg _ x y)
  have hlim : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] → HasFiniteMoment 1 ρ →
      Tendsto (fun n => ∫ x, g (φ n) x ∂ρ) atTop (𝓝 (∫ x, f x ∂ρ)) := by
    intro ρ _ hρ
    refine tendsto_integral_of_dominated_convergence (fun x => dist x x₀)
      (fun n => (hgl _).continuous.aestronglyMeasurable) ?_
      (fun n => Eventually.of_forall fun x => hg0 _ x) (Eventually.of_forall hf)
    exact hρ.integrable_of_lipschitzWith (LipschitzWith.dist_left x₀)
  refine ⟨f, hfl, ?_⟩
  have h1 : Tendsto (fun n => V (F (φ n))) atTop
      (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν))) := by
    simp_rw [← hgV]
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hlim μ hμ).sub (hlim ν hν))
  exact (tendsto_nhds_unique h1 (hF.comp hφ.tendsto_atTop)).trans iSup_subtype

/-- The reduction to a σ-compact carrier: a 1-Lipschitz function and a coupling with equal values.
-/
theorem exists_lipschitzWith_isCoupling [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμt : IsTightMeasureSet {μ}) (hνt : IsTightMeasureSet {ν}) (hμ : HasFiniteMoment 1 μ)
    (hν : HasFiniteMoment 1 ν) : ∃ (f : X → ℝ) (π : Measure (X × X)), LipschitzWith 1 f ∧
      IsCoupling π μ ν ∧ eLpNorm (fun z : X × X => edist z.1 z.2) 1 π =
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  obtain ⟨S, hS, hSm, hμS, hνS⟩ := exists_isSigmaCompact_measure_compl_eq_zero hμt hνt
  have : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.1 hS
  have : SecondCountableTopology S := EMetric.secondCountable_of_sigmaCompact S
  have : StandardBorelSpace S := standardBorelSpace_of_sigmaCompactSpace S
  have hι : MeasurableEmbedding ((↑) : S → X) := MeasurableEmbedding.subtype_coe hSm
  have hmap : ∀ ρ : Measure X, ρ Sᶜ = 0 → (ρ.comap ((↑) : S → X)).map (↑) = ρ := fun ρ hρ => by
    rw [hι.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem]
    exact measure_eq_zero_iff_ae_notMem.1 hρ |>.mono fun x hx => not_not.1 hx
  have hprob : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] → ρ Sᶜ = 0 →
      IsProbabilityMeasure (ρ.comap ((↑) : S → X)) := fun ρ _ hρ => by
    constructor
    have h1 := measure_univ (μ := ρ)
    rw [← hmap ρ hρ, hι.map_apply, preimage_univ] at h1
    exact h1
  let μ' := μ.comap ((↑) : S → X)
  let ν' := ν.comap ((↑) : S → X)
  have : IsProbabilityMeasure μ' := hprob μ hμS
  have : IsProbabilityMeasure ν' := hprob ν hνS
  have : Nonempty S := μ'.nonempty_of_neZero
  have hmom : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] → ρ Sᶜ = 0 → HasFiniteMoment 1 ρ →
      HasFiniteMoment 1 (ρ.comap ((↑) : S → X)) := by
    intro ρ _ hρ hm
    let x₀ : S := Classical.arbitrary S
    refine hasFiniteMoment_def.2 ⟨x₀, ?_⟩
    have h1 : MemLp (fun y => edist (x₀ : X) y) 1 ρ := hm.memLp (by fun_prop)
    rw [← hmap ρ hρ] at h1
    exact (memLp_map_measure_iff h1.aestronglyMeasurable hι.measurable.aemeasurable).1 h1
  have hμ' := hmom μ hμS hμ
  have hν' := hmom ν hνS hν
  obtain ⟨g, hg, hgeq⟩ := exists_lipschitzWith_integral_sub_eq_iSup hμ' hν'
  rw [← wassersteinEDist_one_eq_iSup hμ' hν'] at hgeq
  -- the function
  classical
  obtain ⟨f, hf, hfg⟩ := LipschitzOnWith.extend_real (s := S)
    (f := fun x => if h : x ∈ S then g ⟨x, h⟩ else 0) (K := 1) (by
      rw [lipschitzOnWith_iff_restrict]
      convert hg using 1
      ext x
      simp)
  have hfg' : ∀ x : S, f x = g x := fun x => by
    rw [← hfg x.2]
    simp
  have hint : ∀ ρ : Measure X, ρ Sᶜ = 0 → ∫ x, f x ∂ρ = ∫ x, g x ∂(ρ.comap ((↑) : S → X)) := by
    intro ρ hρ
    conv_lhs => rw [← hmap ρ hρ]
    rw [hι.integral_map]
    simp_rw [hfg']
  -- the coupling
  have hd : Continuous fun z : S × S => edist z.1 z.2 := continuous_edist
  obtain ⟨σ, hσ⟩ := exists_isOptimalCoupling_of_isTightMeasureSet
    (isTightMeasureSet_of_sigmaCompactSpace μ') (isTightMeasureSet_of_sigmaCompactSpace ν')
    hd.lowerSemicontinuous
  let φ : S × S → X × X := Prod.map (↑) (↑)
  have hφ : MeasurableEmbedding φ := hι.prodMap hι
  have hπ : IsCoupling (σ.map φ) μ ν := by
    have := hσ.toIsCoupling.map hι.measurable hι.measurable
    rwa [hmap μ hμS, hmap ν hνS] at this
  refine ⟨f, σ.map φ, hf, hπ, ?_⟩
  have hdm : AEStronglyMeasurable (fun z : S × S => edist z.1 z.2) σ :=
    measurable_edist.aestronglyMeasurable
  have hdφ : AEStronglyMeasurable (fun z : X × X => edist z.1 z.2) (σ.map φ) :=
    hφ.aestronglyMeasurable_map_iff.2 hdm
  rw [eLpNorm_map_measure hdφ hφ.measurable.aemeasurable, hint μ hμS, hint ν hνS, hgeq]
  exact ((isOptimalCoupling_edist_rpow_iff (p := 1) measurable_edist one_ne_zero
    ENNReal.one_ne_top).1 (by simpa using hσ)).2

/-- **Kantorovich–Rubinstein duality** for tight probability measures with finite first moment on an
arbitrary metric space. -/
theorem wassersteinEDist_one_eq_iSup_of_isTight [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμt : IsTightMeasureSet {μ}) (hνt : IsTightMeasureSet {ν}) (hμ : HasFiniteMoment 1 μ)
    (hν : HasFiniteMoment 1 ν) : wassersteinEDist 1 μ ν =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  obtain ⟨f, π, hf, hπ, h⟩ := exists_lipschitzWith_isCoupling hμt hνt hμ hν
  refine le_antisymm ?_ (iSup₂_le fun f hf =>
    ofReal_integral_sub_integral_le_wassersteinEDist_one hf (hμ.integrable_of_lipschitzWith hf)
      (hν.integrable_of_lipschitzWith hf))
  exact (wassersteinEDist_le hπ 1).trans (h.le.trans (le_iSup₂ (f := fun (f : X → ℝ)
    (_ : LipschitzWith 1 f) => ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)) f hf))

/-- The supremum in the Kantorovich–Rubinstein formula is attained. -/
theorem exists_lipschitzWith_wassersteinEDist_one_eq [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμt : IsTightMeasureSet {μ}) (hνt : IsTightMeasureSet {ν})
    (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) : ∃ f : X → ℝ, LipschitzWith 1 f ∧
      wassersteinEDist 1 μ ν = ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  obtain ⟨f, π, hf, hπ, h⟩ := exists_lipschitzWith_isCoupling hμt hνt hμ hν
  exact ⟨f, hf, le_antisymm ((wassersteinEDist_le hπ 1).trans h.le)
    (ofReal_integral_sub_integral_le_wassersteinEDist_one hf (hμ.integrable_of_lipschitzWith hf)
      (hν.integrable_of_lipschitzWith hf))⟩

/-- An optimal coupling for the distance exists. -/
theorem exists_isCoupling_eLpNorm_eq_wassersteinEDist_one [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμt : IsTightMeasureSet {μ}) (hνt : IsTightMeasureSet {ν})
    (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) : ∃ π : Measure (X × X),
      IsCoupling π μ ν ∧ eLpNorm (fun z : X × X => edist z.1 z.2) 1 π = wassersteinEDist 1 μ ν := by
  obtain ⟨f, π, hf, hπ, h⟩ := exists_lipschitzWith_isCoupling hμt hνt hμ hν
  exact ⟨π, hπ, le_antisymm (h.le.trans (ofReal_integral_sub_integral_le_wassersteinEDist_one hf
    (hμ.integrable_of_lipschitzWith hf) (hν.integrable_of_lipschitzWith hf)))
    (wassersteinEDist_le hπ 1)⟩

end Tight

section Dobrushin

variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ ν : Measure X}

omit [MeasurableEq X] in
/-- The mass that a coupling moves is at least `sup_A (μ A - ν A)`. -/
theorem iSup_measure_sub_le_measure_ne {π : Measure (X × X)} (hπ : IsCoupling π μ ν) :
    (⨆ (A : Set X) (_ : MeasurableSet A), μ A - ν A) ≤ π {z | z.1 ≠ z.2} := by
  refine iSup₂_le fun A hA => tsub_le_iff_right.2 ?_
  rw [← hπ.measure_prod_univ hA, ← hπ.measure_univ_prod hA, add_comm]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ⟨x, y⟩ ⟨hx, -⟩
  by_cases h : x = y
  · exact Or.inl ⟨mem_univ _, h ▸ hx⟩
  · exact Or.inr h

/-- A maximal coupling, for a Hahn decomposition `s` of `μ` and `ν`. -/
theorem exists_isCoupling_measure_ne_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set X} (hs : IsHahnDecomposition μ ν s) :
    ∃ π : Measure (X × X), IsCoupling π μ ν ∧ π {z | z.1 ≠ z.2} ≤ μ sᶜ - ν sᶜ := by
  have hdiag : MeasurableSet {z : X × X | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  let m : Measure X := μ.restrict s + ν.restrict sᶜ
  have hmμ : m ≤ μ := by
    calc m ≤ μ.restrict s + μ.restrict sᶜ := add_le_add_right hs.ge_on_compl _
      _ = μ := Measure.restrict_add_restrict_compl hs.measurableSet
  have hmν : m ≤ ν := by
    calc m ≤ ν.restrict s + ν.restrict sᶜ := add_le_add_left hs.le_on _
      _ = ν := Measure.restrict_add_restrict_compl hs.measurableSet
  have hd := m.isCoupling_diagonalCoupling
  obtain ⟨ρ, -, hπ, hρ⟩ := exists_isCoupling_add_of_le_marginals (π := m.diagonalCoupling)
    (μ := μ) (ν := ν) (by simp) (hd.fst_eq.le.trans hmμ) (hd.snd_eq.le.trans hmν)
  refine ⟨_, hπ, ?_⟩
  have h0 : m.diagonalCoupling {z | z.1 ≠ z.2} = 0 := by
    refine (Measure.diagonalCoupling_apply m hdiag.compl).trans ?_
    simp
  have h1 : m.diagonalCoupling univ = μ s + ν sᶜ := by
    rw [← hd.measure_univ_left]
    simp [m]
  calc (m.diagonalCoupling + ρ) {z | z.1 ≠ z.2} ≤ ρ univ := by
        rw [add_apply, h0, zero_add]
        exact measure_mono (subset_univ _)
    _ = μ sᶜ - ν sᶜ := by
        rw [hρ, h1, ← tsub_tsub, ← measure_compl hs.measurableSet (measure_ne_top _ _)]

/-- **Dobrushin's formula.** The least probability of `x ≠ y` for a coupling of two probability
measures `μ` and `ν` is `sup_A (μ A - ν A)`. -/
theorem isLeast_measure_ne_coupling [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsLeast {v | ∃ π : Measure (X × X), IsCoupling π μ ν ∧ v = π {z | z.1 ≠ z.2}}
      (⨆ (A : Set X) (_ : MeasurableSet A), μ A - ν A) := by
  refine ⟨?_, fun v ⟨π, hπ, hv⟩ => hv ▸ iSup_measure_sub_le_measure_ne hπ⟩
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  obtain ⟨π, hπ, h⟩ := exists_isCoupling_measure_ne_le hs
  exact ⟨π, hπ, le_antisymm (iSup_measure_sub_le_measure_ne hπ) (h.trans
    (le_iSup₂ (f := fun (A : Set X) (_ : MeasurableSet A) => μ A - ν A) sᶜ
      hs.measurableSet.compl))⟩

/-- Dobrushin's formula with the total variation distance, in the normalization in which mutually
singular probability measures have distance `2`. -/
theorem isLeast_measure_ne_coupling_etvDist [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsLeast {v | ∃ π : Measure (X × X), IsCoupling π μ ν ∧ v = π {z | z.1 ≠ z.2}}
      (etvDist μ ν / 2) := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have h1 : ν s - μ s = μ sᶜ - ν sᶜ := by
    rw [prob_compl_eq_one_sub hs.measurableSet, prob_compl_eq_one_sub hs.measurableSet]
    have h2 := prob_le_one (μ := ν) (s := s)
    have h3 : ν s ≠ ∞ := measure_ne_top _ _
    exact (ENNReal.sub_sub_sub_cancel_left ENNReal.one_ne_top h2).symm
  have h : etvDist μ ν / 2 = μ sᶜ - ν sᶜ := by
    rw [hs.etvDist_eq, h1, ← two_mul, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have hsup : (⨆ (A : Set X) (_ : MeasurableSet A), μ A - ν A) = μ sᶜ - ν sᶜ := by
    obtain ⟨π, hπ, h⟩ := exists_isCoupling_measure_ne_le hs
    exact le_antisymm ((iSup_measure_sub_le_measure_ne hπ).trans h)
      (le_iSup₂ (f := fun (A : Set X) (_ : MeasurableSet A) => μ A - ν A) sᶜ
        hs.measurableSet.compl)
  rw [h, ← hsup]
  exact isLeast_measure_ne_coupling

end Dobrushin

end TopComb
