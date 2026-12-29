module

public import TopComb.CenterTransversal.Measures
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ClopenBox
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Ham sandwich cuts that touch every set

J. H. Elton and T. P. Hill, *Ham Sandwich with Mayo: A Stronger Conclusion to the Classical Ham
Sandwich Theorem*, arXiv:0901.2589. A hyperplane `{x | ⟪u, x⟫ = c}` bisects a finite measure `μ` if
each of its two open half-spaces has at most half of the mass of `μ` (`Bisects`). The hyperplane
itself may have positive measure. The common bisecting hyperplane of `n` measures on `ℝⁿ` can be
chosen so that it also meets the support of each measure.

* `exists_hyperplane_bisects`: the ham sandwich theorem for finite Borel measures.
* `exists_hyperplane_bisects_inter_nonempty`: if the measures `μ i` are concentrated on nonempty
  compact sets `K i`, some hyperplane bisects each `μ i` and meets each `K i`.
* `exists_hyperplane_bisects_inter_support`: measures with compact support.
* `exists_hyperplane_bisects_of_finite`: measures with finitely many atoms.
* `exists_hyperplane_bisecting_finsets`: finite sets, with a point of each on the hyperplane.
* `exists_hyperplane_bisecting_bounded_sets`: bounded sets and Lebesgue measure, with a point of the
  closure of each on the hyperplane.

The results are stated for at most `n` measures on a Euclidean space of dimension `n ≥ 1`.

**Proof.** A point mass `δ` at a point of `K i` is added to each `μ i`. If a hyperplane bisects the
sum and does not meet `K i`, then `δ = ±(2 μ i (U) - μ i (K i))`, where `U` is the part of `K i` on
one side, an open and closed subset of `K i`. A compact metric space has only countably many of
these, so that every `δ` outside a countable set gives a bisecting hyperplane that meets all sets
`K i`. The limit of such hyperplanes for `δ → 0` has the required properties.
-/

@[expose] public section

open Filter MeasureTheory Module Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TopComb.MassPartition

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The hyperplane `{x | ⟪u, x⟫ = c}` bisects the measure `μ`: each of the two open half-spaces has
at most half of the mass. The definition of arXiv:0901.2589. -/
def Bisects (μ : Measure E) (u : E) (c : ℝ) : Prop :=
  μ {x | c < ⟪u, x⟫_ℝ} ≤ μ univ / 2 ∧ μ {x | ⟪u, x⟫_ℝ < c} ≤ μ univ / 2

end Defs

/-- A compact metrizable space has only countably many subsets that are open and closed. -/
theorem countable_clopens (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] : Countable (Clopens X) := by
  have key : ∀ s : Clopens X, ∃ t : Finset (countableBasis X), s.1 = (SetLike.coe t).sUnion :=
    fun s => eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
      (isBasis_countableBasis X) s.1 s.2.1.isCompact s.2.2
  choose f hf using key
  refine Function.Injective.countable (f := f) fun s t h => ?_
  ext1
  change s.carrier = t.carrier
  rw [hf s, hf t, h]

/-- If every point of `S` lies in almost all sets `T k`, and `μ (T k) ≤ a k → b`, then `μ S ≤ b`. -/
theorem measure_le_of_forall_eventually_mem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {T : ℕ → Set X} {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (hS : ∀ x ∈ S, ∀ᶠ k in atTop, x ∈ T k)
    (hT : ∀ k, μ (T k) ≤ a k) (ha : Tendsto a atTop (𝓝 b)) : μ S ≤ b := by
  have hsub : S ⊆ ⋃ N : ℕ, ⋂ k ≥ N, T k := fun x hx => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hS x hx)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
  have hmono : Monotone fun N : ℕ => ⋂ k ≥ N, T k := fun M N h x hx =>
    mem_iInter₂.2 fun k hk => mem_iInter₂.1 hx k (le_trans h hk)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => ge_of_tendsto ha ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (measure_mono fun x hx => mem_iInter₂.1 hx k hk).trans (hT k)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {ι : Type*} [Fintype ι]

omit [BorelSpace E] in
/-- The two sides of a hyperplane are exchanged if `(u, c)` is replaced by `(-u, -c)`. -/
theorem Bisects.neg {μ : Measure E} {u : E} {c : ℝ} (h : Bisects μ u c) : Bisects μ (-u) (-c) := by
  simpa [Bisects, inner_neg_left, and_comm] using h

/-- A hyperplane bisects the restriction of `μ` to `A` if and only if each open half-space contains
at most half of `A`, measured by `μ`. -/
theorem bisects_restrict_iff {μ : Measure E} {A : Set E} {u : E} {c : ℝ} :
    Bisects (μ.restrict A) u c ↔ μ (A ∩ {x | c < ⟪u, x⟫_ℝ}) ≤ μ A / 2 ∧
      μ (A ∩ {x | ⟪u, x⟫_ℝ < c}) ≤ μ A / 2 := by
  rw [Bisects, Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop)),
    Measure.restrict_apply (measurableSet_lt (by fun_prop) measurable_const),
    Measure.restrict_apply_univ, inter_comm _ A, inter_comm _ A]

/-- **The ham sandwich theorem** for finite Borel measures that may charge hyperplanes: at most `n`
measures on a Euclidean space of dimension `n ≥ 1` have a common bisecting hyperplane. For measures
with finitely many atoms this is Lemma 2 of arXiv:0901.2589. -/
theorem exists_hyperplane_bisects [FiniteDimensional ℝ E] [Nontrivial E]
    (h : Fintype.card ι ≤ finrank ℝ E) (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ i, Bisects (μ i) u c := by
  obtain ⟨φ, hφ, a, ha⟩ := CenterTransversal.exists_hyperplane_half_le h μ
  let v : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hv : ∀ x, ⟪v, x⟫_ℝ = φ x := fun x => InnerProductSpace.toDual_symm_apply
  have hv0 : v ≠ 0 := by simpa [v] using hφ
  have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hv0, ‖v‖⁻¹ * a, fun i => ?_⟩
  have hm : Measurable φ := φ.continuous.measurable
  have half : ∀ S T : Set E, MeasurableSet S → Sᶜ = T → μ i univ / 2 ≤ μ i S →
      μ i T ≤ μ i univ / 2 := fun S T hS hT hle => by
    rw [← hT, measure_compl hS (measure_ne_top _ _), tsub_le_iff_right]
    calc μ i univ = μ i univ / 2 + μ i univ / 2 := (ENNReal.add_halves _).symm
      _ ≤ _ := by gcongr
  constructor
  · refine half _ _ (measurableSet_le hm measurable_const) ?_ (ha i).2
    ext x
    simp [real_inner_smul_left, hv, mul_lt_mul_iff_right₀ hn]
  · refine half _ _ (measurableSet_le measurable_const hm) ?_ (ha i).1
    ext x
    simp [real_inner_smul_left, hv, mul_lt_mul_iff_right₀ hn]

/-- If a hyperplane bisects `μ + δ • dirac x` and misses the compact set `K` that contains `x` and
on which `μ` is concentrated, then `δ` is determined up to sign by an open and closed part
of `K`. -/
private theorem exists_clopens_of_bisects {μ : Measure E} [IsFiniteMeasure μ] {K : Set E}
    (hμ : μ Kᶜ = 0) {x : E} (hx : x ∈ K) {δ : ℝ} (hδ : 0 ≤ δ) {u : E} {c : ℝ}
    (hb : Bisects (μ + ENNReal.ofReal δ • Measure.dirac x) u c) (hK : ∀ y ∈ K, ⟪u, y⟫_ℝ ≠ c) :
    ∃ U : Clopens K, δ = 2 * μ.real ((↑) '' (U : Set K)) - μ.real univ ∨
      δ = μ.real univ - 2 * μ.real ((↑) '' (U : Set K)) := by
  have hcont : Continuous fun y : K => ⟪u, (y : E)⟫_ℝ := by fun_prop
  have hP : MeasurableSet {y : E | c < ⟪u, y⟫_ℝ} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hN : MeasurableSet {y : E | ⟪u, y⟫_ℝ < c} :=
    measurableSet_lt (by fun_prop) measurable_const
  let U : Clopens K := ⟨{y : K | c < ⟪u, (y : E)⟫_ℝ}, by
    have : {y : K | c < ⟪u, (y : E)⟫_ℝ} = {y : K | c ≤ ⟪u, (y : E)⟫_ℝ} := by
      ext y
      exact ⟨fun h => le_of_lt (mem_ofPred_eq ▸ h), fun h => lt_of_le_of_ne h (hK y y.2).symm⟩
    rw [this]
    exact isClosed_le continuous_const hcont, isOpen_lt continuous_const hcont⟩
  have hU : μ.real ((↑) '' (U : Set K)) = μ.real {y | c < ⟪u, y⟫_ℝ} := by
    have : ((↑) '' (U : Set K) : Set E) = {y | c < ⟪u, y⟫_ℝ} ∩ K := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨y, h2⟩, h1, rfl⟩
    rw [this, measureReal_def, measure_inter_conull hμ, measureReal_def]
  have hsum : μ.real {y | ⟪u, y⟫_ℝ < c} = μ.real univ - μ.real {y | c < ⟪u, y⟫_ℝ} := by
    rw [← measureReal_compl hP]
    refine measureReal_congr ?_
    filter_upwards [mem_ae_iff.2 hμ] with y hy
    refine ⟨fun h => not_lt.2 (le_of_lt h), fun h => lt_of_le_of_ne (not_lt.1 h) (hK y hy)⟩
  have hdir := Measure.smul_finite (Measure.dirac x) (ENNReal.ofReal_ne_top (r := δ))
  have hreal : ∀ S : Set E, MeasurableSet S →
      (μ + ENNReal.ofReal δ • Measure.dirac x).real S = μ.real S + δ * S.indicator 1 x := by
    intro S hS
    rw [measureReal_add_apply, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hδ,
      measureReal_def, measureReal_def, Measure.dirac_apply' _ hS]
    by_cases h : x ∈ S <;> simp [h]
  have hle : ∀ S : Set E, (μ + ENNReal.ofReal δ • Measure.dirac x) S ≤
      (μ + ENNReal.ofReal δ • Measure.dirac x) univ / 2 →
      (μ + ENNReal.ofReal δ • Measure.dirac x).real S ≤
        (μ + ENNReal.ofReal δ • Measure.dirac x).real univ / 2 := by
    intro S hS
    have := ENNReal.toReal_mono (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero) hS
    rwa [ENNReal.toReal_div] at this
  have h1 := hle _ hb.1
  have h2 := hle _ hb.2
  rw [hreal _ hP, hreal _ MeasurableSet.univ] at h1
  rw [hreal _ hN, hreal _ MeasurableSet.univ, hsum] at h2
  refine ⟨U, ?_⟩
  rw [hU]
  rcases lt_or_gt_of_ne (hK x hx) with hlt | hgt
  · left
    simp [hlt, hlt.le] at h1 h2
    linarith
  · right
    simp [hgt, hgt.le] at h1 h2
    linarith

/-- A bisecting hyperplane that meets the compact sets `K i`, for the measures with an additional
small point mass. -/
private theorem exists_pointMass_bisects [FiniteDimensional ℝ E] [Nontrivial E]
    (h : Fintype.card ι ≤ finrank ℝ E) (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    {K : ι → Set E} (hK : ∀ i, IsCompact (K i)) (hμ : ∀ i, μ i (K i)ᶜ = 0) {x : ι → E}
    (hx : ∀ i, x i ∈ K i) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ i,
      Bisects (μ i + ENNReal.ofReal δ • Measure.dirac (x i)) u c ∧ ∃ y ∈ K i, ⟪u, y⟫_ℝ = c := by
  let B : Set ℝ := ⋃ i, (range (fun U : Clopens (K i) =>
      2 * (μ i).real ((↑) '' (U : Set (K i))) - (μ i).real univ) ∪
    range (fun U : Clopens (K i) =>
      (μ i).real univ - 2 * (μ i).real ((↑) '' (U : Set (K i)))))
  have hB : B.Countable := countable_iUnion fun i => by
    have := isCompact_iff_compactSpace.1 (hK i)
    have := countable_clopens (K i)
    exact (countable_range _).union (countable_range _)
  obtain ⟨δ, hδ, hδB⟩ := (hB.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hε)
  have hfin : ∀ i, IsFiniteMeasure (μ i + ENNReal.ofReal δ • Measure.dirac (x i)) := fun i => by
    have := Measure.smul_finite (Measure.dirac (x i)) (ENNReal.ofReal_ne_top (r := δ))
    infer_instance
  obtain ⟨u, hu, c, hc⟩ :=
    exists_hyperplane_bisects h fun i => μ i + ENNReal.ofReal δ • Measure.dirac (x i)
  refine ⟨δ, hδ, u, hu, c, fun i => ⟨hc i, ?_⟩⟩
  by_contra! hne
  obtain ⟨U, hU⟩ := exists_clopens_of_bisects (hμ i) (hx i) hδ.1.le (hc i) hne
  exact hδB (mem_iUnion.2 ⟨i, hU.imp (fun h => ⟨U, h.symm⟩) fun h => ⟨U, h.symm⟩⟩)

/-- At most `n` finite Borel measures `μ i` on a Euclidean space of dimension `n ≥ 1`, concentrated
on nonempty compact sets `K i`, have a common bisecting hyperplane that meets each `K i`. The
measures may be zero. This is a common form of Theorem 5 and Corollary 7 of arXiv:0901.2589. -/
theorem exists_hyperplane_bisects_inter_nonempty [FiniteDimensional ℝ E] [Nontrivial E]
    (h : Fintype.card ι ≤ finrank ℝ E) (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    {K : ι → Set E} (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty)
    (hμ : ∀ i, μ i (K i)ᶜ = 0) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ i,
      Bisects (μ i) u c ∧ ({x | ⟪u, x⟫_ℝ = c} ∩ K i).Nonempty := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
    exact ⟨u, hu, 0, fun i => isEmptyElim i⟩
  choose x hx using hne
  choose δ hδ u hu c hc using fun k : ℕ =>
    exists_pointMass_bisects h μ hK hμ hx (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  choose y hyK hyc using fun k i => (hc k i).2
  have hcpt : IsCompact (Metric.sphere (0 : E) 1 ×ˢ univ.pi K) :=
    (isCompact_sphere _ _).prod (isCompact_univ_pi hK)
  obtain ⟨⟨v, z⟩, hvz, θ, hθ, hlim⟩ := hcpt.tendsto_subseq (x := fun k => (u k, y k)) fun k =>
    ⟨mem_sphere_zero_iff_norm.2 (hu k), fun i _ => hyK k i⟩
  have hv : Tendsto (fun k => u (θ k)) atTop (𝓝 v) := (continuous_fst.tendsto _).comp hlim
  have hz : ∀ i, Tendsto (fun k => y (θ k) i) atTop (𝓝 (z i)) := fun i =>
    (((continuous_apply i).comp continuous_snd).tendsto _).comp hlim
  have hcz : ∀ i, Tendsto (fun k => c (θ k)) atTop (𝓝 ⟪v, z i⟫_ℝ) := fun i =>
    (hv.inner (hz i)).congr fun k => hyc (θ k) i
  have hδ0 : Tendsto (fun k => ENNReal.ofReal (δ (θ k))) atTop (𝓝 0) := by
    have h1 : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun k => (hδ k).1.le)
      (fun k => (hδ k).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.tendsto_ofReal (h1.comp hθ.tendsto_atTop)
  refine ⟨v, mem_sphere_zero_iff_norm.1 hvz.1, ⟪v, z i₀⟫_ℝ, fun i => ⟨?_, z i, ?_, hvz.2 i trivial⟩⟩
  · have ha : Tendsto (fun k => (μ i univ + ENNReal.ofReal (δ (θ k))) / 2) atTop
        (𝓝 (μ i univ / 2)) := by
      have := ENNReal.Tendsto.div_const (hδ0.const_add (μ i univ))
        (Or.inr (two_ne_zero (α := ℝ≥0∞)))
      rwa [add_zero] at this
    have hle : ∀ k, ∀ S : Set E, (μ i + ENNReal.ofReal (δ (θ k)) • Measure.dirac (x i)) S ≤
        (μ i + ENNReal.ofReal (δ (θ k)) • Measure.dirac (x i)) univ / 2 →
        μ i S ≤ (μ i univ + ENNReal.ofReal (δ (θ k))) / 2 := fun k S hS => by
      refine ((Measure.le_add_right le_rfl : μ i ≤ _) S).trans (hS.trans_eq ?_)
      simp
    have hin : ∀ w : E, Tendsto (fun k => ⟪u (θ k), w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ) := fun w =>
      hv.inner tendsto_const_nhds
    exact ⟨measure_le_of_forall_eventually_mem
        (fun w hw => (hcz i₀).eventually_lt (hin w) hw) (fun k => hle k _ (hc (θ k) i).1.1) ha,
      measure_le_of_forall_eventually_mem
        (fun w hw => (hin w).eventually_lt (hcz i₀) hw) (fun k => hle k _ (hc (θ k) i).1.2) ha⟩
  · exact tendsto_nhds_unique (hcz i) (hcz i₀)

/-- Theorem 5 of arXiv:0901.2589: at most `n` nonzero finite Borel measures with compact support on
a Euclidean space of dimension `n ≥ 1` have a common bisecting hyperplane that meets the support of
each measure. -/
theorem exists_hyperplane_bisects_inter_support [FiniteDimensional ℝ E] [Nontrivial E]
    (h : Fintype.card ι ≤ finrank ℝ E) (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    (h0 : ∀ i, μ i ≠ 0) (hc : ∀ i, IsCompact (μ i).support) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ i,
      Bisects (μ i) u c ∧ ({x | ⟪u, x⟫_ℝ = c} ∩ (μ i).support).Nonempty :=
  have := FiniteDimensional.proper_real E
  exists_hyperplane_bisects_inter_nonempty h μ hc (fun i => Measure.nonempty_support (h0 i))
    fun _ => Measure.measure_compl_support

/-- Theorem 1 of arXiv:0901.2589: at most `n` nonzero finite measures on a Euclidean space of
dimension `n ≥ 1`, each concentrated on a finite set, have a common bisecting hyperplane that has
positive measure for each of them. -/
theorem exists_hyperplane_bisects_of_finite [FiniteDimensional ℝ E] [Nontrivial E]
    (h : Fintype.card ι ≤ finrank ℝ E) (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    (h0 : ∀ i, μ i ≠ 0) {S : ι → Set E} (hS : ∀ i, (S i).Finite) (hμ : ∀ i, μ i (S i)ᶜ = 0) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ i, Bisects (μ i) u c ∧ 0 < μ i {x | ⟪u, x⟫_ℝ = c} := by
  let K : ι → Set E := fun i => {x ∈ S i | μ i {x} ≠ 0}
  have hKμ : ∀ i, μ i (K i)ᶜ = 0 := fun i => by
    have h1 : μ i {x ∈ S i | μ i {x} = 0} = 0 := by
      refine (measure_null_iff_singleton ((hS i).subset (sep_subset _ _)).countable).2 ?_
      exact fun x hx => hx.2
    refine measure_mono_null (fun x hx => ?_) (measure_union_null (hμ i) h1)
    by_cases hxS : x ∈ S i
    · exact Or.inr ⟨hxS, by_contra fun hne => hx ⟨hxS, hne⟩⟩
    · exact Or.inl hxS
  obtain ⟨u, hu, c, hc⟩ := exists_hyperplane_bisects_inter_nonempty h μ
    (fun i => ((hS i).subset (sep_subset _ _)).isCompact) (fun i => by
      by_contra hne
      have := hKμ i
      rw [show K i = ∅ from not_nonempty_iff_eq_empty.1 hne, compl_empty,
        Measure.measure_univ_eq_zero] at this
      exact h0 i this) hKμ
  refine ⟨u, hu, c, fun i => ⟨(hc i).1, ?_⟩⟩
  obtain ⟨x, hx, hxK⟩ := (hc i).2
  exact (pos_iff_ne_zero.2 hxK.2).trans_le (measure_mono (singleton_subset_iff.2 hx))

omit [MeasurableSpace E] [BorelSpace E] in
open scoped Classical in
/-- Corollary 3 of arXiv:0901.2589: at most `n` nonempty finite sets in a Euclidean space of
dimension `n ≥ 1` have a common bisecting hyperplane that contains a point of each set. Each open
half-space contains at most half of the points of each set. -/
theorem exists_hyperplane_bisecting_finsets [FiniteDimensional ℝ E] [Nontrivial E]
    (h : Fintype.card ι ≤ finrank ℝ E) (A : ι → Finset E) (hA : ∀ i, (A i).Nonempty) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ i,
      ((A i).filter fun x => c < ⟪u, x⟫_ℝ).card ≤ ((A i).card : ℝ) / 2 ∧
      ((A i).filter fun x => ⟪u, x⟫_ℝ < c).card ≤ ((A i).card : ℝ) / 2 ∧
      ∃ x ∈ A i, ⟪u, x⟫_ℝ = c := by
  borelize E
  let μ : ι → Measure E := fun i => Measure.count.restrict (A i)
  have hcount : ∀ i, ∀ P : E → Prop, MeasurableSet {x | P x} →
      μ i {x | P x} = ((A i).filter P).card := fun i P hP => by
    rw [Measure.restrict_apply hP, ← Measure.count_apply_finset]
    congr 1
    ext x
    simp [and_comm]
  have huniv : ∀ i, μ i univ = (A i).card := fun i => by
    rw [Measure.restrict_apply_univ, Measure.count_apply_finset]
  have hfin : ∀ i, IsFiniteMeasure (μ i) := fun i => ⟨by simp [huniv]⟩
  obtain ⟨u, hu, c, hc⟩ := exists_hyperplane_bisects_inter_nonempty h μ
    (fun i => (A i).finite_toSet.isCompact) (fun i => (A i).coe_nonempty.2 (hA i))
    fun i => by rw [Measure.restrict_apply (A i).measurableSet.compl]; simp
  have conv : ∀ a b : ℕ, (a : ℝ≥0∞) ≤ b / 2 → (a : ℝ) ≤ b / 2 := fun a b hab => by
    simpa using ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top b) two_ne_zero) hab
  refine ⟨u, hu, c, fun i => ⟨conv _ _ ?_, conv _ _ ?_, ?_⟩⟩
  · rw [← hcount i _ (measurableSet_lt measurable_const (by fun_prop)), ← huniv]
    exact (hc i).1.1
  · rw [← hcount i _ (measurableSet_lt (by fun_prop) measurable_const), ← huniv]
    exact (hc i).1.2
  · obtain ⟨x, hx, hxA⟩ := (hc i).2
    exact ⟨x, hxA, hx⟩

/-- **Ham sandwich with mayo**, Corollary 7 of arXiv:0901.2589: at most `n` nonempty bounded sets in
a Euclidean space of dimension `n ≥ 1` have a hyperplane that bisects each of them in Lebesgue
measure and meets the closure of each. There the sets are Borel sets of positive measure; here null
sets are allowed, and for sets that are not measurable `volume` is the outer measure. -/
theorem exists_hyperplane_bisecting_bounded_sets [FiniteDimensional ℝ E] [Nontrivial E]
    (h : Fintype.card ι ≤ finrank ℝ E) (A : ι → Set E) (hA : ∀ i, (A i).Nonempty)
    (hb : ∀ i, Bornology.IsBounded (A i)) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ i,
      volume (A i ∩ {x | c < ⟪u, x⟫_ℝ}) ≤ volume (A i) / 2 ∧
      volume (A i ∩ {x | ⟪u, x⟫_ℝ < c}) ≤ volume (A i) / 2 ∧
      ({x | ⟪u, x⟫_ℝ = c} ∩ closure (A i)).Nonempty := by
  have := FiniteDimensional.proper_real E
  have hfin : ∀ i, IsFiniteMeasure (volume.restrict (A i)) := fun i =>
    ⟨by simpa using (hb i).measure_lt_top⟩
  obtain ⟨u, hu, c, hc⟩ := exists_hyperplane_bisects_inter_nonempty h
    (fun i => volume.restrict (A i)) (fun i => (hb i).isCompact_closure)
    (fun i => (hA i).closure) fun i => by
      rw [Measure.restrict_apply isClosed_closure.measurableSet.compl,
        (disjoint_compl_left_iff_subset.2 subset_closure).inter_eq, measure_empty]
  refine ⟨u, hu, c, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := bisects_restrict_iff.1 (hc i).1
  exact ⟨h1, h2, (hc i).2⟩

end TopComb.MassPartition
