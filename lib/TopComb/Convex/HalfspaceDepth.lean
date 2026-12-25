module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Layercake
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Quantile

/-!
# Points of large halfspace depth

B. Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*, Pacific J.
Math. 10 (1960), 1257–1261. For a finite measure `μ` on a real vector space of dimension `n` the set
`TopComb.depthRegion μ c` consists of the points `P` such that every closed halfspace that contains
`P` has measure at least `c · μ(E)`.

* Theorem 1 (`TopComb.depthRegion_nonempty`): the region for `c = 1/(n + 1)` is not empty.
* Theorem 2 (`TopComb.centroid_mem_depthRegion`): for a convex body `K` and the volume in `K` the
  centroid of `K` belongs to the region for `c = (n/(n + 1))ⁿ`, and so to the region for `c = 1/e`
  (`TopComb.centroid_mem_depthRegion_exp`).

Theorem 1 is proved with Helly's theorem. In the proof of Theorem 2 the symmetrization of the paper
is replaced by Jensen's inequality: if `X` is the height of a random point of `K` and
`G(t) = P(X ≥ t)`, then `G^{1/n}` is concave by the Brunn–Minkowski inequality, and the mean of
`G(X)^{1/n}` is at least `n/(n + 1)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Module Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology Pointwise

namespace TopComb

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The points `P` such that every closed halfspace `{x | a ≤ φ x}` that contains `P` has at least
the measure `c · μ(E)`. This is the set `𝒞(μ, c)` of B. Grünbaum, *Partitions of mass-distributions
and of convex bodies by hyperplanes* (1960). -/
def depthRegion (μ : Measure E) (c : ℝ) : Set E :=
  {P | ∀ (φ : E →L[ℝ] ℝ) (a : ℝ), a ≤ φ P → c * μ.real univ ≤ μ.real {x | a ≤ φ x}}

/-- It suffices to consider halfspaces with `P` on the boundary. -/
theorem mem_depthRegion_iff {μ : Measure E} [IsFiniteMeasure μ] {c : ℝ} {P : E} :
    P ∈ depthRegion μ c ↔ ∀ φ : E →L[ℝ] ℝ, c * μ.real univ ≤ μ.real {x | φ P ≤ φ x} :=
  ⟨fun h φ => h φ _ le_rfl, fun h φ a ha => (h φ).trans
    (measureReal_mono fun _ hx => ha.trans hx)⟩

theorem depthRegion_anti (μ : Measure E) {c d : ℝ} (h : c ≤ d) :
    depthRegion μ d ⊆ depthRegion μ c := fun _ hP φ a ha =>
  (mul_le_mul_of_nonneg_right h measureReal_nonneg).trans (hP φ a ha)

end Definition

/-! ### Theorem 1 -/

section CenterPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem exists_measure_lt (μ : Measure E) [IsFiniteMeasure μ] (φ : E →L[ℝ] ℝ) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ a : ℝ, μ {x | a < φ x} < ε := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun k : ℕ => {x | (k : ℝ) < φ x})
    (fun k => (measurableSet_lt measurable_const φ.continuous.measurable).nullMeasurableSet)
    (fun k l hkl x (hx : (l : ℝ) < φ x) =>
      (lt_of_le_of_lt (Nat.cast_le.2 hkl) hx : (k : ℝ) < φ x)) ⟨0, measure_ne_top _ _⟩
  have hempty : ⋂ k : ℕ, {x | (k : ℝ) < φ x} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (φ x)
    exact (mem_iInter.1 hx k).not_gt hk
  rw [hempty, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨k, hk⟩

omit [FiniteDimensional ℝ E] in
theorem exists_lt_measure_lt (μ : Measure E) [IsFiniteMeasure μ] (φ : E →L[ℝ] ℝ) (b : ℝ) {ε : ℝ≥0∞}
    (hε : μ {x | b ≤ φ x} < ε) : ∃ a < b, μ {x | a < φ x} < ε := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun k : ℕ => {x | b - 1 / ((k : ℝ) + 1) < φ x})
    (fun k => (measurableSet_lt measurable_const φ.continuous.measurable).nullMeasurableSet)
    (fun k l hkl x (hx : b - 1 / ((l : ℝ) + 1) < φ x) => (lt_of_le_of_lt
      (sub_le_sub_left (Nat.one_div_le_one_div hkl) _) hx : b - 1 / ((k : ℝ) + 1) < φ x))
    ⟨0, measure_ne_top _ _⟩
  have hinter : ⋂ k : ℕ, {x | b - 1 / ((k : ℝ) + 1) < φ x} = {x | b ≤ φ x} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h => ?_, fun h k => (sub_lt_self b Nat.one_div_pos_of_nat).trans_le h⟩
    by_contra hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hx))
    have := h k
    linarith
  rw [hinter] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, sub_lt_self b Nat.one_div_pos_of_nat, hk⟩

/-- **The centerpoint theorem for measures**, Theorem 1 of B. Grünbaum, *Partitions of
mass-distributions and of convex bodies by hyperplanes* (1960): for every finite Borel measure `μ`
on a real vector space `E` of dimension `n` there is a point such that every closed halfspace that
contains it has measure at least `μ(E)/(n + 1)`. -/
theorem depthRegion_nonempty (μ : Measure E) [IsFiniteMeasure μ] :
    (depthRegion μ (1 / ((finrank ℝ E : ℝ) + 1))).Nonempty := by
  let n := finrank ℝ E
  rcases eq_or_ne (μ univ) 0 with hμ | hμ
  · exact ⟨0, fun φ a _ => by simp [measureReal_def, hμ]⟩
  let ε : ℝ≥0∞ := μ univ / ((n : ℝ≥0∞) + 1)
  have hn0 : ((n : ℝ≥0∞) + 1) ≠ 0 := by simp
  have hnt : ((n : ℝ≥0∞) + 1) ≠ ∞ := by simp
  have hε : 0 < ε := ENNReal.div_pos hμ hnt
  -- the halfspaces whose complement has small measure
  let ι := {p : (E →L[ℝ] ℝ) × ℝ // μ {x | p.2 < p.1 x} < ε}
  let F : ι → Set E := fun p => {x | p.1.1 x ≤ p.1.2}
  have hconv : ∀ p, Convex ℝ (F p) := fun p => convex_halfSpace_le p.1.1.toLinearMap.isLinear _
  have hclosed : ∀ p, IsClosed (F p) := fun p => isClosed_le p.1.1.continuous continuous_const
  -- any `n + 1` of them have a common point
  have hsmall : ∀ I : Finset ι, I.card ≤ n + 1 → (⋂ i ∈ I, F i).Nonempty := by
    intro I hI
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hcover : (univ : Set E) ⊆ ⋃ i ∈ I, {x | i.1.2 < i.1.1 x} := fun x _ => by
      by_contra hx
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hx
      exact (hempty ▸ mem_iInter₂.2 hx : x ∈ (∅ : Set E))
    have hIne : I.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.1 h] at hcover
      simpa using hcover (mem_univ (0 : E))
    have h1 : μ univ < I.card • ε := by
      calc μ univ ≤ ∑ i ∈ I, μ {x | i.1.2 < i.1.1 x} :=
            (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
        _ < ∑ i ∈ I, ε := ENNReal.sum_lt_sum_of_nonempty hIne fun i _ => i.2
        _ = I.card • ε := by rw [Finset.sum_const]
    have h2 : I.card • ε ≤ μ univ := by
      calc I.card • ε ≤ (n + 1) • ε := nsmul_le_nsmul_left hε.le hI
        _ = μ univ := by
          rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ENNReal.mul_div_cancel hn0 hnt]
    exact absurd h1 (not_lt.2 h2)
  have hfinite : ∀ I : Finset ι, (⋂ i ∈ I, F i).Nonempty := fun I =>
    Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => hconv i) fun J _ hJ => hsmall J hJ
  -- finitely many of them have a bounded intersection
  let e := (finBasis ℝ E).equivFunL
  have hup : ∀ i, ∃ a : ℝ, μ {x | a < ((ContinuousLinearMap.proj i).comp
      (e : E →L[ℝ] Fin n → ℝ)) x} < ε := fun i => exists_measure_lt μ _ hε
  have hlow : ∀ i, ∃ a : ℝ, μ {x | a < (-(ContinuousLinearMap.proj i).comp
      (e : E →L[ℝ] Fin n → ℝ)) x} < ε := fun i => exists_measure_lt μ _ hε
  choose a ha using hup
  choose b hb using hlow
  have hbox : IsCompact (e ⁻¹' Icc (fun i => -b i) a) :=
    e.toHomeomorph.isCompact_preimage.2 isCompact_Icc
  classical
  obtain ⟨P, -, hP⟩ := hbox.inter_iInter_nonempty F hclosed fun u => by
    obtain ⟨x, hx⟩ := hfinite (u ∪ (Finset.univ.image fun i => (⟨(_, a i), ha i⟩ : ι)) ∪
      (Finset.univ.image fun i => (⟨(_, b i), hb i⟩ : ι)))
    rw [mem_iInter₂] at hx
    refine ⟨x, ⟨fun i => ?_, fun i => ?_⟩, mem_iInter₂.2 fun i hi =>
      hx i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))⟩
    · have := hx _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have : -(e x i) ≤ b i := this
      linarith
    · exact hx _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨P, mem_depthRegion_iff.2 fun φ => ?_⟩
  by_contra hφ
  have hlt : μ {x | φ P ≤ φ x} < ε := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | φ P ≤ φ x}),
      ENNReal.ofReal_lt_iff_lt_toReal ENNReal.toReal_nonneg
        (ENNReal.div_ne_top (measure_ne_top _ _) hn0), ENNReal.toReal_div]
    have h : ((n : ℝ≥0∞) + 1).toReal = (n : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]
      simp
    rw [h, div_eq_inv_mul, ← one_div]
    exact not_le.1 hφ
  obtain ⟨a', ha', hlt'⟩ := exists_lt_measure_lt μ φ (φ P) hlt
  exact (mem_iInter.1 hP ⟨(φ, a'), hlt'⟩ : φ P ≤ a').not_gt ha'

end CenterPoint

/-! ### Theorem 2 -/

section Centroid

/-- If `X` has the law `ν` and `H(t) = P(X ≥ t)`, then `P(H(X) < u) ≤ u`. -/
theorem measure_measure_Ici_lt_le (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ≥0∞) :
    ν {t | ν (Ici t) < u} ≤ u := by
  have hanti : Antitone fun t => ν (Ici t) := fun s t h => measure_mono (Ici_subset_Ici.2 h)
  have hmeas : MeasurableSet {t | ν (Ici t) < u} := hanti.measurable measurableSet_Iio
  rw [hmeas.measure_eq_iSup_isCompact]
  refine iSup₂_le fun C hC => iSup_le fun hCc => ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨t, ht, hmin⟩ := hCc.exists_isLeast hne
    exact (measure_mono fun s hs => hmin hs).trans (hC ht).le

/-- If `X` has the law `ν` and `H(t) = P(X ≥ t)`, then the mean of `H(X)^{1/n}` is at least
`n/(n + 1)`. -/
theorem div_le_integral_rpow (ν : Measure ℝ) [IsProbabilityMeasure ν] {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n + 1) ≤ ∫ t, ν.real (Ici t) ^ ((n : ℝ)⁻¹) ∂ν := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hanti : Antitone fun t => ν.real (Ici t) := fun s t h =>
    measureReal_mono (Ici_subset_Ici.2 h)
  have hmeas : Measurable fun t => ν.real (Ici t) ^ ((n : ℝ)⁻¹) :=
    hanti.measurable.pow_const _
  have hnn : ∀ t, 0 ≤ ν.real (Ici t) ^ ((n : ℝ)⁻¹) := fun t =>
    Real.rpow_nonneg measureReal_nonneg _
  have hle : ∀ t, ν.real (Ici t) ^ ((n : ℝ)⁻¹) ≤ 1 := fun t =>
    Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity)
  have hint : Integrable (fun t => ν.real (Ici t) ^ ((n : ℝ)⁻¹)) ν :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hnn t)]; exact hle t)
  rw [hint.integral_eq_integral_Ioc_meas_le (M := 1) (ae_of_all _ hnn) (ae_of_all _ hle),
    ← intervalIntegral.integral_of_le zero_le_one]
  have hval : ∫ s in (0 : ℝ)..1, (1 - s ^ n) = (n : ℝ) / (n + 1) := by
    rw [intervalIntegral.integral_sub (by simp) (by simp), integral_pow]
    simp
    field_simp
    ring
  rw [← hval]
  have hanti' : Antitone fun s : ℝ => ν.real {a | s ≤ ν.real (Ici a) ^ ((n : ℝ)⁻¹)} :=
    fun s t h => measureReal_mono fun a ha => h.trans ha
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) hanti'.intervalIntegrable fun s hs => ?_
  have hset : {a | s ≤ ν.real (Ici a) ^ ((n : ℝ)⁻¹)} =
      {a | ν (Ici a) < ENNReal.ofReal (s ^ n)}ᶜ := by
    ext a
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, not_lt,
      ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), Real.le_rpow_inv_iff_of_pos hs.1
      measureReal_nonneg hn0, Real.rpow_natCast]
    rfl
  have hmeas' : MeasurableSet {a | ν (Ici a) < ENNReal.ofReal (s ^ n)} :=
    (show Antitone fun t => ν (Ici t) from fun s t h =>
      measure_mono (Ici_subset_Ici.2 h)).measurable measurableSet_Iio
  rw [hset, measureReal_compl hmeas', probReal_univ]
  refine sub_le_sub_left ?_ _
  exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hs.1 _) (measure_measure_Ici_lt_le ν _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smul_add_smul_halfspace_subset {K : Set E} (hK : Convex ℝ K) (e : E) {s t c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) :
    c • {x ∈ K | s ≤ ⟪e, x⟫} + d • {x ∈ K | t ≤ ⟪e, x⟫} ⊆
      {x ∈ K | c * s + d * t ≤ ⟪e, x⟫} := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨hK hx.1 hy.1 hc hd hcd, ?_⟩
  simp only [inner_add_right, inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left hx.2 hc) (mul_le_mul_of_nonneg_left hy.2 hd)

/-- The case of a unit vector. -/
theorem pow_mul_volume_le_of_unit {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hvol : 0 < volume.real K) {e : E} (he : ‖e‖ = 1) :
    ((finrank ℝ E : ℝ) / (finrank ℝ E + 1)) ^ finrank ℝ E * volume.real K ≤
      volume.real {x ∈ K | ⟪e, ⨍ y in K, y⟫ ≤ ⟪e, x⟫} := by
  have hn : finrank ℝ E ≠ 0 := by
    intro h
    have := finrank_zero_iff.1 h
    rw [Subsingleton.elim e 0, norm_zero] at he
    exact zero_ne_one he
  have hn0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hKt : volume K ≠ ∞ := hKc.measure_ne_top
  have hK0 : volume K ≠ 0 := fun h => by simp [measureReal_def, h] at hvol
  have hKne : K.Nonempty := nonempty_of_measure_ne_zero hK0
  have hcont : Continuous fun x : E => ⟪e, x⟫ := by fun_prop
  have := cond_isProbabilityMeasure_of_finite hK0 hKt
  set ν := (volume[|K]).map fun x => ⟪e, x⟫ with hν
  have : IsProbabilityMeasure ν := hν ▸ inferInstance
  have := TauCeti.nullSingletonClass_map_inner_cond he K
  have hKm := hKc.isClosed.measurableSet
  -- the proportion of the volume above the height `t`
  have hH : ∀ t, ν.real (Ici t) = volume.real {x ∈ K | t ≤ ⟪e, x⟫} / volume.real K := fun t => by
    rw [hν, map_measureReal_apply hcont.measurable measurableSet_Ici, measureReal_def,
      cond_apply hKm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul]
    rfl
  have hHcont : Continuous fun t => ν.real (Ici t) := by
    have h1 : (fun t => ν.real (Ici t)) = fun t => 1 - cdf ν t := by
      funext t
      rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
      exact (measureReal_congr Ioi_ae_eq_Ici).symm
    rw [h1]
    exact continuous_const.sub (TauCeti.continuous_cdf_map_inner_cond he hK0 hKt)
  have hgcont : Continuous fun t => ν.real (Ici t) ^ ((finrank ℝ E : ℝ)⁻¹) :=
    hHcont.rpow_const fun _ => Or.inr (by positivity)
  -- its `n`-th root is concave
  let s := (fun x : E => ⟪e, x⟫) '' K
  have hsc : IsClosed s := (hKc.image hcont).isClosed
  have hconc : ConcaveOn ℝ s fun t => ν.real (Ici t) ^ ((finrank ℝ E : ℝ)⁻¹) := by
    refine ⟨hK.linear_image (innerSL ℝ e).toLinearMap, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c d hc hd hcd
    simp only [hH, smul_eq_mul]
    rw [Real.div_rpow measureReal_nonneg hvol.le, Real.div_rpow measureReal_nonneg hvol.le,
      Real.div_rpow measureReal_nonneg hvol.le, mul_div_assoc', mul_div_assoc', ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hvol.le _)
    have hsub := smul_add_smul_halfspace_subset hK e (s := ⟪e, x⟫) (t := ⟪e, y⟫) hc hd hcd
    have hfin : volume {z ∈ K | c * ⟪e, x⟫ + d * ⟪e, y⟫ ≤ ⟪e, z⟫} ≠ ∞ :=
      ne_top_of_le_ne_top hKt (measure_mono (sep_subset _ _))
    refine (TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hn
      (A := {z ∈ K | ⟪e, x⟫ ≤ ⟪e, z⟫}) (B := {z ∈ K | ⟪e, y⟫ ≤ ⟪e, z⟫}) ⟨x, hx, le_rfl⟩
      ⟨y, hy, le_rfl⟩ (hKm.inter (measurableSet_le measurable_const
        hcont.measurable)).nullMeasurableSet hc hd
      (ne_top_of_le_ne_top hfin (measure_mono hsub))).trans ?_
    exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono hsub hfin) (by positivity)
  have hmem : ∀ᵐ t ∂ν, t ∈ s := by
    rw [hν, ae_map_iff (p := fun t => t ∈ s) hcont.aemeasurable hsc.measurableSet]
    exact (ae_cond_mem hKm).mono fun x hx => mem_image_of_mem _ hx
  have hidint : Integrable (fun x : E => x) (volume[|K]) := by
    rw [ProbabilityTheory.cond]
    exact (continuous_id.continuousOn.integrableOn_compact hKc).smul_measure (by simp [hK0])
  have hid : Integrable (fun t : ℝ => t) ν := by
    rw [hν, integrable_map_measure continuous_id'.aestronglyMeasurable hcont.aemeasurable]
    exact hidint.const_inner e
  have hgint : Integrable (fun t => ν.real (Ici t) ^ ((finrank ℝ E : ℝ)⁻¹)) ν :=
    Integrable.of_bound hgcont.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg measureReal_nonneg _)]
      exact Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity))
  have hmean : ∫ t, t ∂ν = ⟪e, ⨍ y in K, y⟫ := by
    rw [hν, integral_map hcont.aemeasurable continuous_id'.aestronglyMeasurable,
      integral_inner hidint, average,
      ProbabilityTheory.cond, Measure.restrict_apply_univ]
  have hJ := ConcaveOn.le_map_integral hconc (f := fun t => t) hgcont.continuousOn hsc hmem
    hid hgint
  rw [hmean] at hJ
  have h1 := (div_le_integral_rpow ν hn).trans hJ
  rw [Real.le_rpow_inv_iff_of_pos (by positivity) measureReal_nonneg hn0, Real.rpow_natCast, hH,
    le_div_iff₀ hvol] at h1
  exact h1

/-- **Grünbaum's theorem on the centroid**, Theorem 2 of B. Grünbaum, *Partitions of
mass-distributions and of convex bodies by hyperplanes* (1960): every closed halfspace that
contains the centroid of the compact convex set `K` of dimension `n` contains at least the part
`(n/(n + 1))ⁿ` of the volume of `K`. -/
theorem centroid_mem_depthRegion {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) :
    ⨍ x in K, x ∈ depthRegion (volume.restrict K)
      (((finrank ℝ E : ℝ) / (finrank ℝ E + 1)) ^ finrank ℝ E) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  refine mem_depthRegion_iff.2 fun φ => ?_
  have hset : (volume.restrict K).real {x | φ (⨍ x in K, x) ≤ φ x} =
      volume.real {x ∈ K | φ (⨍ x in K, x) ≤ φ x} := by
    rw [measureReal_restrict_apply (measurableSet_le measurable_const φ.continuous.measurable),
      inter_comm]
    rfl
  rw [hset, measureReal_restrict_apply_univ]
  rcases (measureReal_nonneg (μ := volume) (s := K)).eq_or_lt with h0 | hvol
  · rw [← h0, mul_zero]
    exact measureReal_nonneg
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective φ
  simp only [InnerProductSpace.toDual_apply_apply]
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [inner_zero_left, le_refl, and_true, ofPred_mem_eq]
    refine mul_le_of_le_one_left hvol.le (pow_le_one₀ (by positivity) ?_)
    rw [div_le_one (by positivity)]
    linarith
  · have hv' : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
    have h := pow_mul_volume_le_of_unit hK hKc hvol (e := ‖v‖⁻¹ • v) (norm_smul_inv_norm hv)
    simpa only [real_inner_smul_left, mul_le_mul_iff_right₀ hv'] using h

/-- The bound of the third remark in Section 4 of B. Grünbaum, *Partitions of mass-distributions and
of convex bodies by hyperplanes* (1960), which does not depend on the dimension: every closed
halfspace that contains the centroid of `K` contains at least the part `1/e` of the volume. -/
theorem centroid_mem_depthRegion_exp {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) :
    ⨍ x in K, x ∈ depthRegion (volume.restrict K) (Real.exp (-1)) := by
  refine depthRegion_anti _ ?_ (centroid_mem_depthRegion hK hKc)
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h | h
  · simp [h]
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast h
  have h1 : 1 + (finrank ℝ E : ℝ)⁻¹ ≤ Real.exp ((finrank ℝ E : ℝ)⁻¹) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  have h2 : (1 + (finrank ℝ E : ℝ)⁻¹) ^ finrank ℝ E ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_inv_cancel₀ hn.ne']
  have h3 : (finrank ℝ E : ℝ) / (finrank ℝ E + 1) = (1 + (finrank ℝ E : ℝ)⁻¹)⁻¹ := by
    field_simp
  rw [h3, inv_pow, Real.exp_neg]
  exact inv_anti₀ (by positivity) h2

end Centroid

end TopComb
