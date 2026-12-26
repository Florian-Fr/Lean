module

public import TopComb.CenterTransversal.CommonProjection
public import TopComb.Convex.HalfspaceDepth
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# The center transversal theorem

R. T. Živaljević and S. T. Vrećica, *An extension of the ham sandwich theorem*, Bull. London Math.
Soc. 22 (1990), 183–186. For `k` finite Borel measures on a real vector space of dimension `d`,
`1 ≤ k ≤ d`, there is an affine subspace of dimension `k - 1` such that every closed halfspace that
contains it has at least the part `1/(d - k + 2)` of each measure.

* `CenterTransversal.exists_subspace_forall_le_measureReal`: the form with orthogonal projections:
  for probability measures on `ℝⁿ` there are a subspace `V` of dimension `m` and a point `x` of `V`
  that is a center point of all images of the measures under the orthogonal projection to `V`.
* `CenterTransversal.exists_affineSubspace`: the theorem for finite measures on a real vector
  space of dimension `r + m`, at most `r + 1` measures, and a subspace of dimension `r`; the part is
  `1/(m + 1)`.
* `CenterTransversal.exists_hyperplane_half_le`: the case `m = 1`, the ham sandwich theorem for
  measures that may charge hyperplanes.

For `r = 0` the theorem is the centerpoint theorem (`TopComb.depthRegion_nonempty`), which is used
in the proof.

**Proof.** The indicator function of `{t | 0 ≤ t}` is replaced by continuous functions that are
larger. Then the approximate center points of the images in `V` form a convex set that is not empty
and varies lower semicontinuously with `V`. The existence of a common approximate center point is
`CenterTransversal.exists_starProjection_eq_of_convex`, and a limit is a center point.
-/

public section

open Filter MeasureTheory Module Set Topology TauCeti TauCeti.finiteGrassmannian
open scoped ENNReal InnerProductSpace

namespace TopComb.CenterTransversal

/-! ### Halfspaces with a continuous weight -/

section Ramp

/-- The function that is `0` for `t ≤ -1/(N+1)`, `1` for `0 ≤ t`, and linear in between. -/
private noncomputable def ramp (N : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (1 + (N + 1) * t))

private theorem continuous_ramp (N : ℕ) : Continuous (ramp N) := by
  unfold ramp; fun_prop

private theorem ramp_nonneg (N : ℕ) (t : ℝ) : 0 ≤ ramp N t := le_max_left _ _

private theorem ramp_le_one (N : ℕ) (t : ℝ) : ramp N t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem ramp_mono (N : ℕ) : Monotone (ramp N) := fun s t h => by
  unfold ramp; gcongr

private theorem ramp_eq_one (N : ℕ) {t : ℝ} (ht : 0 ≤ t) : ramp N t = 1 := by
  have : (0 : ℝ) ≤ (N + 1) * t := by positivity
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem ramp_eq_zero (N : ℕ) {t : ℝ} (ht : t ≤ -(1 / ((N : ℝ) + 1))) : ramp N t = 0 := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h : (N + 1) * t ≤ -1 := by
    calc ((N : ℝ) + 1) * t ≤ (N + 1) * -(1 / ((N : ℝ) + 1)) := by gcongr
      _ = -1 := by field_simp
  rw [ramp, max_eq_left ((min_le_right _ _).trans (by linarith))]

private theorem ramp_succ_le (N : ℕ) (t : ℝ) : ramp (N + 1) t ≤ ramp N t := by
  rcases le_total 0 t with h | h
  · rw [ramp_eq_one _ h, ramp_eq_one _ h]
  · unfold ramp
    push_cast
    gcongr max 0 (min 1 (1 + ?_))
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem continuous_ramp_inner (N : ℕ) (w : E) (s : ℝ) :
    Continuous fun z => ramp N (⟪w, z⟫_ℝ - s) :=
  (continuous_ramp N).comp (by fun_prop)

variable [MeasurableSpace E]

/-- The integral of the weight for the halfspace `{z | s ≤ ⟪w, z⟫}`. -/
private noncomputable def weight (μ : Measure E) (N : ℕ) (w : E) (s : ℝ) : ℝ :=
  ∫ z, ramp N (⟪w, z⟫_ℝ - s) ∂μ

variable [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

private theorem integrable_ramp (N : ℕ) (w : E) (s : ℝ) :
    Integrable (fun z => ramp N (⟪w, z⟫_ℝ - s)) μ :=
  Integrable.of_bound (continuous_ramp_inner N w s).aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (ramp_nonneg _ _)]; exact ramp_le_one _ _)

private theorem continuous_weight (N : ℕ) : Continuous fun p : E × ℝ => weight μ N p.1 p.2 :=
  continuous_of_dominated (fun p => (continuous_ramp_inner N p.1 p.2).aestronglyMeasurable)
    (fun p => ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (ramp_nonneg _ _)]; exact ramp_le_one _ _)
    (integrable_const 1) (ae_of_all _ fun z => (continuous_ramp N).comp (by fun_prop))

private theorem continuous_weight_comp (N : ℕ) {X : Type*} [TopologicalSpace X] {f : X → E}
    {s : X → ℝ} (hf : Continuous f) (hs : Continuous s) :
    Continuous fun q => weight μ N (f q) (s q) :=
  (continuous_weight μ N).comp (hf.prodMk hs)

private theorem weight_anti (N : ℕ) (w : E) : Antitone (weight μ N w) := fun s t h =>
  integral_mono (integrable_ramp μ N w t) (integrable_ramp μ N w s) fun _ =>
    ramp_mono N (sub_le_sub_left h _)

private theorem weight_succ_le (N : ℕ) (w : E) (s : ℝ) : weight μ (N + 1) w s ≤ weight μ N w s :=
  integral_mono (integrable_ramp μ _ w s) (integrable_ramp μ _ w s) fun _ => ramp_succ_le N _

private theorem measureReal_le_weight (N : ℕ) (w : E) (s : ℝ) :
    μ.real {z | s ≤ ⟪w, z⟫_ℝ} ≤ weight μ N w s := by
  have hm : MeasurableSet {z | s ≤ ⟪w, z⟫_ℝ} := measurableSet_le measurable_const (by fun_prop)
  rw [← integral_indicator_one hm]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hm) (integrable_ramp μ N w s)
    fun z => ?_
  by_cases hz : z ∈ {z | s ≤ ⟪w, z⟫_ℝ}
  · rw [indicator_of_mem hz, ramp_eq_one N (sub_nonneg.2 hz)]
    rfl
  · rw [indicator_of_notMem hz]
    exact ramp_nonneg _ _

private theorem weight_le_measureReal (N : ℕ) (w : E) (s : ℝ) {S : Set E} (hS : MeasurableSet S)
    (h : ∀ z ∉ S, ⟪w, z⟫_ℝ - s ≤ -(1 / ((N : ℝ) + 1))) : weight μ N w s ≤ μ.real S := by
  rw [← integral_indicator_one hS]
  refine integral_mono (integrable_ramp μ N w s) ((integrable_const (1 : ℝ)).indicator hS)
    fun z => ?_
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    exact ramp_le_one _ _
  · rw [indicator_of_notMem hz]
    exact (ramp_eq_zero N (h z hz)).le

private theorem le_measureReal_of_forall_weight {c : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 b))
    {w : E} {s : ℝ} (h : ∀ N, c N ≤ weight μ N w s) : b ≤ μ.real {z | s ≤ ⟪w, z⟫_ℝ} := by
  by_contra hlt
  obtain ⟨b', h1, h2⟩ := exists_between (not_le.1 hlt)
  have hb' : 0 < b' := measureReal_nonneg.trans_lt h1
  obtain ⟨a, ha, hab⟩ := exists_lt_measure_lt μ (innerSL ℝ w) s (ε := ENNReal.ofReal b') (by
    rw [ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)]
    exact h1)
  rw [ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)] at hab
  have hN : Tendsto (fun N : ℕ => s - 1 / ((N : ℝ) + 1)) atTop (𝓝 (s - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hN
  obtain ⟨N, hN1, hN2⟩ := ((hN.eventually (lt_mem_nhds ha)).and
    (hc.eventually (lt_mem_nhds h2))).exists
  have hle := weight_le_measureReal μ N w s (S := {z | a < ⟪w, z⟫_ℝ})
    (measurableSet_lt measurable_const (by fun_prop)) fun z hz => by
      have hz' : ⟪w, z⟫_ℝ ≤ a := not_lt.1 hz
      linarith
  exact (hN2.trans_le ((h N).trans hle)).not_gt hab

end Ramp

/-! ### The theorem for probability measures on Euclidean space -/

section Euclidean

variable {m n : ℕ} {ι : Type*} [Fintype ι]

/-- A center point of the projection of `μ` to `V`. -/
private theorem exists_le_measureReal (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (V : finiteGrassmannian ℝ m n) :
    ∃ p ∈ V.toEuclidean, ∀ w ∈ V.toEuclidean,
      1 / ((m : ℝ) + 1) ≤ μ.real {z | ⟪w, p⟫_ℝ ≤ ⟪w, z⟫_ℝ} := by
  have hc : Continuous fun z => V.toEuclidean.orthogonalProjectionOnto z :=
    V.toEuclidean.orthogonalProjectionOnto.continuous
  obtain ⟨p, hp⟩ := depthRegion_nonempty (μ.map fun z => V.toEuclidean.orthogonalProjectionOnto z)
  refine ⟨p, p.2, fun w hw => ?_⟩
  have h := mem_depthRegion_iff.1 hp (innerSL ℝ (⟨w, hw⟩ : V.toEuclidean))
  rw [finrank_toEuclidean, probReal_univ, mul_one, map_measureReal_apply hc.measurable
    (measurableSet_le measurable_const (by fun_prop))] at h
  refine h.trans_eq (congrArg _ (Set.ext fun z => ?_))
  have hz : ⟪(⟨w, hw⟩ : V.toEuclidean), V.toEuclidean.orthogonalProjectionOnto z⟫_ℝ = ⟪w, z⟫_ℝ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  simp only [mem_preimage, mem_ofPred_eq, innerSL_apply_apply, hz]
  rfl

private theorem continuous_starProjection_apply :
    Continuous fun q : finiteGrassmannian ℝ m n × EuclideanSpace ℝ (Fin n) =>
      q.1.toEuclidean.starProjection q.2 :=
  (continuous_starProjection_toEuclidean.comp continuous_fst).clm_apply continuous_snd

private theorem continuous_weight_starProjection (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (N : ℕ) {X : Type*} [TopologicalSpace X]
    {V : X → finiteGrassmannian ℝ m n} {u : X → EuclideanSpace ℝ (Fin n)} {s : X → ℝ}
    (hV : Continuous V) (hu : Continuous u) (hs : Continuous s) :
    Continuous fun q => weight μ N ((V q).toEuclidean.starProjection (u q)) (s q) := by
  have h : Continuous fun q => (V q).toEuclidean.starProjection (u q) :=
    (continuous_starProjection_toEuclidean.comp hV).clm_apply hu
  exact continuous_weight_comp μ N h hs

/-- An approximate center point of the image in `V` is one for the subspaces close to `V`. -/
private theorem exists_eventually_lt_weight (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (N : ℕ) {c : ℝ} (hc : c < 1 / ((m : ℝ) + 1))
    (V : finiteGrassmannian ℝ m n) :
    ∃ p, ∀ᶠ W : finiteGrassmannian ℝ m n in 𝓝 V, ∀ u ∈ Metric.closedBall 0 1,
      c < weight μ N (W.toEuclidean.starProjection u) ⟪W.toEuclidean.starProjection u, p⟫_ℝ := by
  obtain ⟨p, -, hp⟩ := exists_le_measureReal μ V
  let g : finiteGrassmannian ℝ m n × EuclideanSpace ℝ (Fin n) → ℝ := fun q =>
    weight μ N (q.1.toEuclidean.starProjection q.2) ⟪q.1.toEuclidean.starProjection q.2, p⟫_ℝ
  have hg : Continuous g := continuous_weight_starProjection μ N continuous_fst continuous_snd
    (Continuous.inner continuous_starProjection_apply continuous_const)
  have hV (u) : c < g (V, u) := hc.trans_le
    ((hp _ (Submodule.starProjection_apply_mem _ _)).trans (measureReal_le_weight μ N _ _))
  exact ⟨p, (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    (P := fun W u => c < g (W, u)) fun u _ => hg.continuousAt.eventually (lt_mem_nhds (hV u))⟩

/-- The pairs of a subspace `V` and a point `x` of `V` that is a common approximate center point of
the images in `V`. -/
private def approx (μ : ι → Measure (EuclideanSpace ℝ (Fin n))) (N : ℕ) (c : ℝ) :
    Set (finiteGrassmannian ℝ m n × EuclideanSpace ℝ (Fin n)) :=
  {p | p.1.toEuclidean.starProjection p.2 = p.2 ∧ ∀ i, ∀ u ∈ Metric.closedBall 0 1,
    c ≤ weight (μ i) N (p.1.toEuclidean.starProjection u) ⟪u, p.2⟫_ℝ}

variable (μ : ι → Measure (EuclideanSpace ℝ (Fin n))) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
private theorem isClosed_approx (N : ℕ) (c : ℝ) : IsClosed (approx (m := m) μ N c) := by
  simp only [approx, ofPred_and, ofPred_forall]
  exact (isClosed_eq continuous_starProjection_apply continuous_snd).inter
    (isClosed_iInter fun i => isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_weight_starProjection (μ i) N continuous_fst
        continuous_const (continuous_const.inner continuous_snd)))

private theorem approx_nonempty (hm : m ≤ n) (h : Fintype.card ι + m ≤ n + 1) (N : ℕ) {c : ℝ}
    (hc : c < 1 / ((m : ℝ) + 1)) : (approx (m := m) μ N c).Nonempty := by
  obtain ⟨V, x, hx, hV⟩ := exists_starProjection_eq_of_convex hm h
    (fun i V => {x | ∀ u ∈ Metric.closedBall 0 1,
      c < weight (μ i) N (V.toEuclidean.starProjection u) ⟪V.toEuclidean.starProjection u, x⟫_ℝ})
    (fun i V x hx y hy s t hs ht hst u hu => by
      refine (lt_min (hx u hu) (hy u hu)).trans_le ?_
      rw [← (weight_anti (μ i) N _).map_max]
      refine weight_anti (μ i) N _ ?_
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      exact Convex.combo_le_max _ _ hs ht hst)
    fun i V => exists_eventually_lt_weight (μ i) N hc V
  refine ⟨(V, x), Submodule.starProjection_eq_self_iff.2 hx, fun i u hu => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hV i
  have hyu := (hy u hu).le
  rwa [Submodule.inner_starProjection_left_eq_right, hyx] at hyu

private theorem inv_norm_smul_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

omit [Fintype ι] in
private theorem approx_subset [Nonempty ι] {c : ℝ} (hc : 0 < c) :
    ∃ R, approx (m := m) μ 0 c ⊆ univ ×ˢ Metric.closedBall 0 R := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨R, hR⟩ : ∃ R : ℝ, (μ i₀).real {z | R < ‖z‖} < c := by
    have hlim := tendsto_measure_iInter_atTop (μ := μ i₀)
      (s := fun k : ℕ => {z : EuclideanSpace ℝ (Fin n) | (k : ℝ) < ‖z‖})
      (fun k => (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet)
      (fun k l hkl x (hx : (l : ℝ) < ‖x‖) =>
        (lt_of_le_of_lt (Nat.cast_le.2 hkl) hx : (k : ℝ) < ‖x‖)) ⟨0, measure_ne_top _ _⟩
    have hempty : ⋂ k : ℕ, {z : EuclideanSpace ℝ (Fin n) | (k : ℝ) < ‖z‖} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact (mem_iInter.1 hx k).not_gt hk
    rw [hempty, measure_empty] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hc))).exists
    exact ⟨k, (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hk⟩
  refine ⟨max 0 (R + 1), ?_⟩
  rintro ⟨V, x⟩ ⟨hx, hp⟩
  refine ⟨mem_univ _, ?_⟩
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  obtain ⟨hx0, hxR⟩ := max_lt_iff.1 (not_le.1 hlt)
  have hu := inv_norm_smul_mem (norm_pos_iff.1 hx0)
  refine ((hp i₀ _ hu).trans (weight_le_measureReal _ _ _ _ (S := {z | R < ‖z‖})
    (measurableSet_lt measurable_const measurable_norm) fun z hz => ?_)).not_gt hR
  have hz' : ‖z‖ ≤ R := not_lt.1 hz
  have h1 : ⟪‖x‖⁻¹ • x, z⟫_ℝ ≤ ‖z‖ := (real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 hu))
  have h2 : ⟪‖x‖⁻¹ • x, x⟫_ℝ = ‖x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [map_smul, show V.toEuclidean.starProjection x = x from hx, h2]
  norm_num
  linarith

/-- **The center transversal theorem of Živaljević and Vrećica, form with projections.** Let `μ i`
be at most `n - m + 1` probability measures on `ℝⁿ`, `m ≤ n`. There are a linear subspace `V` of
dimension `m` and a point `x` of `V` such that for every `w ∈ V` and every `i` the halfspace
`{z | ⟪w, x⟫ ≤ ⟪w, z⟫}` has measure at least `1/(m + 1)`. -/
theorem exists_subspace_forall_le_measureReal (hm : m ≤ n) (h : Fintype.card ι + m ≤ n + 1) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ V = m ∧ ∃ x ∈ V, ∀ i, ∀ w ∈ V,
      1 / ((m : ℝ) + 1) ≤ (μ i).real {z | ⟪w, x⟫_ℝ ≤ ⟪w, z⟫_ℝ} := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨V⟩ := (finiteGrassmannian.nonempty_iff_le (𝕜 := ℝ)).2 hm
    exact ⟨V.toEuclidean, finrank_toEuclidean V, 0, zero_mem _, isEmptyElim⟩
  let b : ℝ := 1 / ((m : ℝ) + 1)
  have hb : 0 < b := by positivity
  let c : ℕ → ℝ := fun N => b - b / 2 * (1 / ((N : ℝ) + 1))
  have hcb (N : ℕ) : c N < b := sub_lt_self _ (by positivity)
  have hc0 : 0 < c 0 := by simp only [c]; norm_num; linarith
  have hcmono (N : ℕ) : c N ≤ c (N + 1) := by
    simp only [c]
    gcongr
    simp
  have hclim : Tendsto c atTop (𝓝 b) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b / 2)
    simpa only [mul_zero, sub_zero] using h.const_sub b
  obtain ⟨R, hR⟩ := approx_subset (m := m) μ hc0
  obtain ⟨⟨V, x⟩, hV⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N => approx (m := m) μ N (c N))
    (fun N p hp => ⟨hp.1, fun i u hu =>
      (hcmono N).trans ((hp.2 i u hu).trans (weight_succ_le _ _ _ _))⟩)
    (fun N => approx_nonempty μ hm h N (hcb N))
    ((isCompact_univ.prod (isCompact_closedBall _ _)).of_isClosed_subset (isClosed_approx _ _ _) hR)
    fun N => isClosed_approx _ _ _
  rw [mem_iInter] at hV
  refine ⟨V.toEuclidean, finrank_toEuclidean V, x,
    Submodule.starProjection_eq_self_iff.1 (hV 0).1, fun i w hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp only [inner_zero_left, le_refl, ofPred_true, probReal_univ]
    exact (div_le_one (by positivity)).2 (by simp)
  have hlim := le_measureReal_of_forall_weight (μ i) hclim (w := ‖w‖⁻¹ • w)
    (s := ⟪‖w‖⁻¹ • w, x⟫_ℝ) fun N => by
      have := (hV N).2 i _ (inv_norm_smul_mem hw0)
      rwa [show V.toEuclidean.starProjection (‖w‖⁻¹ • w) = ‖w‖⁻¹ • w from
        Submodule.starProjection_eq_self_iff.2 (Submodule.smul_mem _ _ hw)] at this
  simpa only [real_inner_smul_left, mul_le_mul_iff_right₀ (inv_pos.2 (norm_pos_iff.2 hw0))]
    using hlim

end Euclidean

/-! ### Finite measures on finite-dimensional spaces -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- **The center transversal theorem of Živaljević and Vrećica** (1990). Let `μ i` be at most
`r + 1` finite Borel measures on a real vector space of dimension `r + m`. There is an affine
subspace `A` of dimension `r` such that every closed halfspace `{x | a ≤ φ x}` that contains `A`
has measure at least `μ i (E) / (m + 1)` for every `i`. -/
theorem exists_affineSubspace {r m : ℕ} (hE : finrank ℝ E = r + m) (h : Fintype.card ι ≤ r + 1)
    (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ A : AffineSubspace ℝ E, (A : Set E).Nonempty ∧ finrank ℝ A.direction = r ∧
      ∀ i, ∀ (φ : E →L[ℝ] ℝ) (a : ℝ), (∀ x ∈ A, a ≤ φ x) →
        μ i univ / (m + 1) ≤ μ i {x | a ≤ φ x} := by
  classical
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (r + m)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  -- the images, normalized; a point mass in place of the zero measure
  let ν : ι → Measure (EuclideanSpace ℝ (Fin (r + m))) := fun i =>
    if μ i = 0 then Measure.dirac 0 else ((μ i univ)⁻¹ • μ i).map e
  have hν (i : ι) : IsProbabilityMeasure (ν i) := by
    simp only [ν]
    split_ifs with hi
    · infer_instance
    · have : NeZero (μ i) := ⟨hi⟩
      infer_instance
  obtain ⟨V, hV, x, hx, hd⟩ := exists_subspace_forall_le_measureReal (m := m) (n := r + m) ν
    (Nat.le_add_left _ _) (by omega)
  let A : AffineSubspace ℝ E := AffineSubspace.mk' (e.symm x) (Vᗮ.map e.symm.toLinearMap)
  refine ⟨A, ⟨_, AffineSubspace.self_mem_mk' _ _⟩, ?_, fun i φ a ha => ?_⟩
  · have h1 := V.finrank_add_finrank_orthogonal
    rw [hV, finrank_euclideanSpace_fin] at h1
    rw [AffineSubspace.direction_mk', LinearEquiv.finrank_map_eq]
    omega
  by_cases hi : μ i = 0
  · simp [hi]
  -- the normal vector of the halfspace lies in `V`
  let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (r + m)))).symm
    (φ.comp (e.symm : EuclideanSpace ℝ (Fin (r + m)) →L[ℝ] E))
  have hw (z : EuclideanSpace ℝ (Fin (r + m))) : ⟪w, z⟫_ℝ = φ (e.symm z) := by
    simp [w]
  have hmem (v) (hv : v ∈ Vᗮ) (t : ℝ) : a ≤ φ (e.symm x) + t * ⟪w, v⟫_ℝ := by
    have := ha (e.symm x + e.symm (t • v)) (by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_mk' _ ⟨t • v, Vᗮ.smul_mem t hv, rfl⟩)
    rwa [map_add, map_smul, map_smul, ← hw v, smul_eq_mul] at this
  have hwV : w ∈ V := by
    rw [← Submodule.orthogonal_orthogonal V, Submodule.mem_orthogonal']
    intro v hv
    by_contra h0
    have := hmem v hv ((a - φ (e.symm x) - 1) / ⟪w, v⟫_ℝ)
    rw [div_mul_cancel₀ _ h0] at this
    linarith
  have hax : a ≤ ⟪w, x⟫_ℝ := by simpa [hw] using hmem 0 (zero_mem _) 0
  have key := (hd i w hwV).trans (measureReal_mono (fun z hz => hax.trans hz) :
    (ν i).real {z | ⟪w, x⟫_ℝ ≤ ⟪w, z⟫_ℝ} ≤ (ν i).real {z | a ≤ ⟪w, z⟫_ℝ})
  have hm : MeasurableSet {z | a ≤ ⟪w, z⟫_ℝ} := measurableSet_le measurable_const (by fun_prop)
  have hset : e ⁻¹' {z | a ≤ ⟪w, z⟫_ℝ} = {x | a ≤ φ x} := by
    ext y
    simp [hw]
  have h0 : μ i univ ≠ 0 := by simpa using hi
  rw [measureReal_def, show ν i = ((μ i univ)⁻¹ • μ i).map e from ite_eq_right hi,
    Measure.map_apply e.continuous.measurable hm, hset, smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0)
      (measure_ne_top _ _)), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h0)
      (Or.inl (measure_ne_top _ _))] at key
  rwa [div_eq_mul_inv, mul_comm, ← one_div]

/-- **The ham sandwich theorem for arbitrary finite Borel measures**, the case `m = 1` of the center
transversal theorem: for at most `d` finite Borel measures on a real vector space of dimension
`d ≥ 1` there is a hyperplane such that both closed halfspaces bounded by it have at least half of
each measure. The hyperplane itself may have positive measure. -/
theorem exists_hyperplane_half_le [Nontrivial E] (h : Fintype.card ι ≤ finrank ℝ E)
    (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ φ : E →L[ℝ] ℝ, φ ≠ 0 ∧ ∃ a : ℝ, ∀ i,
      μ i univ / 2 ≤ μ i {x | a ≤ φ x} ∧ μ i univ / 2 ≤ μ i {x | φ x ≤ a} := by
  have hpos : 0 < finrank ℝ E := finrank_pos
  obtain ⟨A, ⟨x, hx⟩, hr, hA⟩ := exists_affineSubspace (r := finrank ℝ E - 1) (m := 1) (by omega)
    (by omega) μ
  obtain ⟨f, hf, hle⟩ := A.direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 fun htop => by
    rw [htop, finrank_top] at hr
    omega)
  let φ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have hφ : ∀ y ∈ A, φ y = φ x := fun y hy => by
    have : f (y -ᵥ x) = 0 := hle (AffineSubspace.vsub_mem_direction hy hx)
    rwa [vsub_eq_sub, map_sub, sub_eq_zero] at this
  refine ⟨φ, fun h0 => hf (LinearMap.ext fun y => DFunLike.congr_fun h0 y), φ x, fun i => ?_⟩
  have h1 := hA i φ (φ x) fun y hy => (hφ y hy).ge
  have h2 := hA i (-φ) (-φ x) fun y hy => neg_le_neg (hφ y hy).le
  rw [Nat.cast_one, one_add_one_eq_two] at h1 h2
  exact ⟨h1, by simpa using h2⟩

end General

end TopComb.CenterTransversal
