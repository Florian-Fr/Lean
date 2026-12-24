module

public import TopComb.TransformationGroups.SmoothSpecial.Scaling

/-!
# Smoothing of equivariant maps near the boundary of the orbit space

Let `σ : V × E → N` be a product slice, where the group `K` acts transitively on the unit sphere of
`V`. The main result `TopComb.IsSliceMap.exists_smooth` changes a `K`-equivariant map
`f : V × E → N` over the orbit space near `0 × L`, `L ⊆ E` compact, to a map which is smooth there,
and which remains smooth where `f` is smooth. This is the local step for the smooth approximation of
equivariant maps in Section VI.6 of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972.

The condition `TopComb.HasLinearConjugations` on the representation of `K` says that the maps
`k v₀ ↦ s⁻¹ k s v₀` of the unit sphere, for `s ∈ N(H) ∩ N(K)`, are linear.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [MulAction G N]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [ChartedSpace HN N]
  {K H : Subgroup G} [DistribMulAction K V] {v₀ : V}
  {σ f : V × E → N}

/-- A smooth cut-off function of the norm. -/
theorem exists_norm_cutoff {b : ℝ} (hb : 0 < b) : ∃ β : V → ℝ, ContDiff ℝ ∞ β ∧
    (∀ v, β v ∈ Icc (0 : ℝ) 1) ∧ (∀ v, ‖v‖ ≤ b / 2 → β v = 1) ∧ (∀ v, b ≤ ‖v‖ → β v = 0) ∧
    ∀ v w, ‖v‖ = ‖w‖ → β v = β w := by
  have hd : 0 < b ^ 2 - (b / 2) ^ 2 := by nlinarith
  refine ⟨fun v ↦ Real.smoothTransition ((b ^ 2 - ‖v‖ ^ 2) / (b ^ 2 - (b / 2) ^ 2)), ?_,
    fun v ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun v hv ↦ ?_,
    fun v hv ↦ ?_, fun v w hvw ↦ ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  · refine Real.smoothTransition.one_of_one_le ((one_le_div hd).2 ?_)
    have := pow_le_pow_left₀ (norm_nonneg v) hv 2
    linarith
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    have := pow_le_pow_left₀ hb.le hv 2
    linarith
  · beta_reduce
    rw [hvw]

variable [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] [T2Space N] [FiniteDimensional ℝ EG]
  [I.Boundaryless] [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℝ V]
  [SMulCommClass K ℝ V] [ContinuousSMul K V] [ContinuousSMul G N] [FiniteDimensional ℝ E]

omit [I.Boundaryless] in
/-- **Replacement by a homogeneous map.** Let `f` be smooth on the open set `U`, and let `A` be a
compact set with `0 × A ⊆ U`. There is a map `f'`, smooth on `U`, that agrees with `f` for
`‖v‖ ≥ b` and for `y` off a compact set `J ⊆ W`, such that `f'(r v₀, y) = n(y) σ(r v₀, y)` for `y`
near `A` and small `r`, where `n` is smooth modulo `H`. -/
theorem IsSliceMap.exists_homogeneous (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ)
    (hf : IsSliceMap K σ f) {U : Set (V × E)} (hU : IsOpen U)
    (hfU : ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f U) {A W : Set E} (hA : IsCompact A)
    (hAU : ∀ y ∈ A, ((0 : V), y) ∈ U) (hW : IsOpen W) (hAW : A ⊆ W) {b : ℝ} (hb : 0 < b) :
    ∃ f', IsSliceMap K σ f' ∧ ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f' U ∧
      (∃ J ⊆ W, IsCompact J ∧ ∀ v y, (b ≤ ‖v‖ ∨ y ∉ J) → f' (v, y) = f (v, y)) ∧
      ∃ UA, IsOpen UA ∧ A ⊆ UA ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ n : E → G,
        (∀ y ∈ UA, n y ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) ∧
        (∀ y ∈ UA, SmoothModAt I H n y) ∧
        ∀ r y, 0 ≤ r → r ≤ ε → y ∈ UA → f' (r • v₀, y) = n y • σ (r • v₀, y) := by
  choose g hg using hf.exists_eq
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hU₀ : IsOpen {y : E | ((0 : V), y) ∈ U} := hU.preimage (Continuous.prodMk_right _)
  -- A smooth function `α` with support in `W` and in the region where `f` is smooth.
  obtain ⟨J, hJ, hAJ, hJW⟩ := exists_compact_between hA (hW.inter hU₀)
    fun y hy ↦ ⟨hAW hy, hAU y hy⟩
  obtain ⟨J', hJ', hAJ', hJ'J⟩ := exists_compact_between hA isOpen_interior hAJ
  obtain ⟨α, hα, hα01, hα1, hα0⟩ : ∃ α : E → ℝ, ContDiff ℝ ∞ α ∧ (∀ y, α y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ J', α y = 1) ∧ ∀ y ∉ J, α y = 0 := by
    obtain ⟨α, h1, h2, h3⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
      (isOpen_interior (s := J)).isClosed_compl hJ'.isClosed
      (Set.disjoint_left.2 fun y hy hy' ↦ hy (hJ'J hy'))
    exact ⟨α, α.contMDiff.contDiff, h3, fun y hy ↦ h2 hy,
      fun y hy ↦ h1 fun hy' ↦ hy (interior_subset hy')⟩
  obtain ⟨c, hc, hcb, hcU⟩ : ∃ c, 0 < c ∧ c ≤ b ∧ ∀ v y, ‖v‖ < c → y ∈ J → (v, y) ∈ U := by
    obtain ⟨O, O', hO, -, h0O, hJO', hOO'⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : V))) hJ hU (by
        rintro ⟨v, y⟩ ⟨hv, hy⟩
        obtain rfl : v = 0 := hv
        exact (hJW hy).2)
    obtain ⟨c, hc, hcO⟩ := Metric.isOpen_iff.1 hO 0 (h0O rfl)
    exact ⟨min c b, lt_min hc hb, min_le_right _ _, fun v y hv hy ↦
      hOO' ⟨hcO (mem_ball_zero_iff.2 (hv.trans_le (min_le_left _ _))), hJO' hy⟩⟩
  obtain ⟨β, hβ, hβ01, hβ1, hβ0, hβn⟩ := exists_norm_cutoff (V := V) hc
  let t : V × E → ℝ := fun q ↦ 1 - α q.2 * β q.1
  have ht : ContDiff ℝ ∞ t :=
    contDiff_const.sub ((hα.comp contDiff_snd).mul (hβ.comp contDiff_fst))
  have ht1 : ∀ v y, (c ≤ ‖v‖ ∨ y ∉ J) → t (v, y) = 1 := by
    intro v y hvy
    simp only [t]
    rcases hvy with hv | hy
    · rw [hβ0 v hv, mul_zero, sub_zero]
    · rw [hα0 y hy, zero_mul, sub_zero]
  have ht0 : ∀ v y, ‖v‖ ≤ c / 2 → y ∈ J' → t (v, y) = 0 := fun v y hv hy ↦ by
    simp only [t]
    rw [hα1 y hy, hβ1 v hv, one_mul, sub_self]
  -- The scaling is smooth at the relevant points.
  have hΘ : ∀ z : ℝ × (V × E), (z.1 • z.2.1, z.2.2) ∈ U →
      ContMDiffAt 𝓘(ℝ, ℝ × (V × E)) IN ∞ (scaleMap σ g) z :=
    fun z hz ↦ contMDiffAt_scaleMap hσ hg hU hfU hz
  have hΘ0 : ∀ y, ((0 : V), y) ∈ U → ∀ v, ContinuousAt (scaleMap σ g) (0, (v, y)) :=
    fun y hy v ↦ (hΘ (0, (v, y)) (by rwa [zero_smul])).continuousAt
  have htJ : ∀ v y, t (v, y) = 0 → ((0 : V), y) ∈ U := by
    intro v y h0
    by_contra hy
    have h1 : y ∉ J := fun h' ↦ hy (hJW h').2
    rw [ht1 v y (Or.inr h1)] at h0
    exact one_ne_zero h0
  have hs : ContDiff ℝ ∞ (fun q : V × E ↦ (t q, q)) := ht.prodMk contDiff_id
  -- The map `n`.
  have hn : ∀ y, ∃ n : G, ((0 : V), y) ∈ U →
      n ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G) ∧
      ∀ r : ℝ, 0 ≤ r → scaleMap σ g (0, (r • v₀, y)) = n • σ (r • v₀, y) := by
    intro y
    by_cases hy : ((0 : V), y) ∈ U
    · obtain ⟨n, hn, hn'⟩ := exists_scaleMap_zero h hσ hf hg (hΘ0 y hy)
      exact ⟨n, fun _ ↦ ⟨hn, hn'⟩⟩
    · exact ⟨1, fun h' ↦ absurd h' hy⟩
  choose n hn using hn
  refine ⟨fun q ↦ scaleMap σ g (t q, q), ⟨?_, fun k v y ↦ ?_, fun q ↦ ?_⟩, fun q hq ↦ ?_,
    ⟨J, fun y hy ↦ (hJW hy).1, hJ, fun v y hvy ↦ ?_⟩, interior J', isOpen_interior, hAJ',
    c / 2, by positivity, n, fun y hy ↦ ?_, fun y hy ↦ ?_, fun r y hr hr' hy ↦ ?_⟩
  · refine continuous_iff_continuousAt.2 fun q ↦ ?_
    refine ContinuousAt.comp (g := scaleMap σ g) ?_ hs.continuous.continuousAt
    by_cases h0 : t q = 0
    · rw [h0]
      exact hΘ0 q.2 (htJ q.1 q.2 h0) q.1
    · exact continuousAt_scaleMap hσ hf.continuous hg h0
  · have h1 : t (k • v, y) = t (v, y) := by
      simp only [t]
      rw [hβn (k • v) v (h.norm_smul k v)]
    rw [h1]
    exact scaleMap_smul hσ hf.smul hg (fun h0 ↦ hΘ0 y (htJ v y h0)) k v
  · exact exists_scaleMap_eq fun h0 ↦ hΘ0 q.2 (htJ q.1 q.2 h0) q.1
  · refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.comp (g := scaleMap σ g) q (hΘ _ ?_)
      hs.contMDiff.contMDiffAt)
    obtain ⟨v, y⟩ := q
    by_cases hvy : c ≤ ‖v‖ ∨ y ∉ J
    · change (t (v, y) • v, y) ∈ U
      rwa [ht1 v y hvy, one_smul]
    · push Not at hvy
      have h1 := mul_nonneg (hα01 y).1 (hβ01 v).1
      have h2 := mul_le_mul (hα01 y).2 (hβ01 v).2 (hβ01 v).1 zero_le_one
      have h3 : 0 ≤ t (v, y) := by simp only [t]; linarith
      have h4 : t (v, y) ≤ 1 := by simp only [t]; linarith
      refine hcU _ y ?_ hvy.2
      rw [norm_smul, Real.norm_of_nonneg h3]
      exact (mul_le_of_le_one_left (norm_nonneg v) h4).trans_lt hvy.1
  · beta_reduce
    rw [ht1 v y (hvy.imp_left hcb.trans), scaleMap_one hg]
  · exact (hn y (hJW (interior_subset (hJ'J (interior_subset hy)))).2).1
  · have hyU := (hJW (interior_subset (hJ'J (interior_subset hy)))).2
    refine h.smoothModAt hσ (n := n) (y₀ := y) ?_
    have h1 : ContMDiffAt 𝓘(ℝ, E) IN ∞ (fun y ↦ scaleMap σ g (0, (v₀, y))) y := by
      refine ContMDiffAt.comp (g := scaleMap σ g) (f := fun y : E ↦ ((0 : ℝ), (v₀, y))) y
        (hΘ (0, (v₀, y)) (by rwa [zero_smul])) ?_
      exact (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU₀.mem_nhds hyU] with y' hy'
    have h2 := (hn y' hy').2 1 zero_le_one
    rw [one_smul] at h2
    exact h2.symm
  · have hyU := (hJW (interior_subset (hJ'J (interior_subset hy)))).2
    beta_reduce
    rw [ht0 (r • v₀) y (by rwa [norm_smul, h.norm_eq_one, mul_one, Real.norm_of_nonneg hr])
      (interior_subset hy)]
    exact (hn y hyU).2 r hr

variable (K H v₀) in
/-- **Linearity of the conjugations.** For every `s ∈ N(H) ∩ N(K)` the map `k v₀ ↦ s⁻¹ k s v₀` of
the unit sphere is the restriction of a linear map. -/
def HasLinearConjugations : Prop :=
  ∀ s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)),
    ∃ T : V →ₗ[ℝ] V, ∀ k : K, T (k • v₀) = conjElement s k • v₀

omit [T2Space N] [ContinuousSMul G N] [FiniteDimensional ℝ E] [IsTopologicalGroup G]
  [CompactSpace G] in
/-- **Smoothness of homogeneous maps.** Let `f(r v₀, y) = s(y) σ(r v₀, y)` for `r ≤ ε` and `y ∈ O`,
where `s` has values in `N(H) ∩ N(K)` and is smooth modulo `H`. If the conjugations are linear, then
`f` is smooth for `‖v‖ < ε` and `y ∈ O`. -/
theorem IsSliceMap.contMDiffOn_of_homogeneous (h : IsSphereRep K H v₀)
    (hσ : IsProductSlice I IN K σ) (hf : IsSliceMap K σ f) (hlin : HasLinearConjugations K H v₀)
    {O : Set E} (hO : IsOpen O) {ε : ℝ} {s : E → G}
    (hsQ : ∀ y ∈ O, s y ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))
    (hs : ∀ y ∈ O, SmoothModAt I H s y)
    (hfs : ∀ r y, 0 ≤ r → r ≤ ε → y ∈ O → f (r • v₀, y) = s y • σ (r • v₀, y)) :
    ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f (Metric.ball 0 ε ×ˢ O) := by
  set Q := Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)
  have hHQ : H ≤ Q := le_inf Subgroup.le_normalizer fun a ha ↦ Subgroup.le_normalizer (h.le ha)
  rintro ⟨v₁, y₁⟩ ⟨hv₁, hy₁⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨s', hs', hss'⟩ := hs y₁ hy₁
  have hP := h.isRayBase hσ
  let _ := subgroupChartedSpace I h.isClosed
  have hsm : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I K) 𝓘(ℝ, V) ∞ K V :=
    isSmoothSubgroupAction_linear I h.isClosed V
  have hs'Q : ∀ y ∈ O, (s' y : G ⧸ H) = s y → s' y ∈ Q := by
    intro y hy hsy
    have h1 := Q.mul_mem (hsQ y hy) (hHQ (QuotientGroup.eq.1 hsy.symm))
    rwa [mul_inv_cancel_left] at h1
  -- The values of the linear maps `T_{s'(y)}` on an orthonormal basis.
  let B := stdOrthonormalBasis ℝ V
  have hB : ∀ i, ∃ c : E → V, ContDiffAt ℝ ∞ c y₁ ∧ ∀ᶠ y in 𝓝 y₁, ∀ hy : s' y ∈ Q,
      ∀ T : V →ₗ[ℝ] V, (∀ k : K, T (k • v₀) = conjElement ⟨s' y, hy⟩ k • v₀) → T (B i) = c y := by
    intro i
    obtain ⟨k, hk⟩ := h.exists_smul_eq (B i) (B.orthonormal.1 i)
    obtain ⟨r, hr, hrk⟩ := exists_contMDiffAt_retraction_subgroup I h.isClosed
      (conjElement ⟨s' y₁, hs'Q y₁ hy₁ hss'.self_of_nhds⟩ k)
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (fun y ↦ (s' y)⁻¹ * k * s' y) y₁ :=
      (hs'.inv.mul contMDiffAt_const).mul hs'
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, SubgroupModelSpace I K) ∞
        (fun y ↦ r ((s' y)⁻¹ * k * s' y)) y₁ := ContMDiffAt.comp y₁ hr h1
    refine ⟨fun y ↦ r ((s' y)⁻¹ * k * s' y) • v₀,
      (ContMDiffAt.smul h2 contMDiffAt_const).contDiffAt, ?_⟩
    filter_upwards [h1.continuousAt.eventually hrk] with y hy hyQ T hT
    rw [← hk, hT, hy (conjElement ⟨s' y, hyQ⟩ k) rfl]
  choose c hc hcT using hB
  let T : V × E → V := fun q ↦ ∑ i, inner ℝ (B i) q.1 • c i q.2
  have hTd : ContDiffAt ℝ ∞ T (v₁, y₁) := by
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.smul ?_ ?_
    · exact ((innerSL ℝ (B i)).contDiff.comp contDiff_fst).contDiffAt
    · exact ContDiffAt.comp (v₁, y₁) (hc i) contDiffAt_snd
  have hF : ContMDiffAt 𝓘(ℝ, V × E) IN ∞ (fun q : V × E ↦ s' q.2 • σ (T q, q.2)) (v₁, y₁) := by
    have h1 : ContMDiffAt 𝓘(ℝ, V × E) I ∞ (fun q : V × E ↦ s' q.2) (v₁, y₁) :=
      ContMDiffAt.comp (g := s') (v₁, y₁) hs' contDiff_snd.contMDiff.contMDiffAt
    exact ContMDiffAt.comp (g := fun p : G × (V × E) ↦ p.1 • σ p.2) (v₁, y₁)
      hσ.contMDiff_smul.contMDiffAt (h1.prodMk (hTd.prodMk contDiffAt_snd).contMDiffAt)
  refine hF.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in 𝓝 y₁, y ∈ O ∧ (s' y : G ⧸ H) = s y ∧ ∀ i, ∀ hy : s' y ∈ Q,
      ∀ T : V →ₗ[ℝ] V, (∀ k : K, T (k • v₀) = conjElement ⟨s' y, hy⟩ k • v₀) → T (B i) = c i y :=
    (show ∀ᶠ y in 𝓝 y₁, y ∈ O from hO.mem_nhds hy₁).and (hss'.and (eventually_all.2 hcT))
  filter_upwards [continuous_snd.continuousAt.eventually hev,
    (Metric.isOpen_ball.preimage continuous_fst).mem_nhds
      (show (v₁, y₁) ∈ Prod.fst ⁻¹' Metric.ball (0 : V) ε from hv₁)] with ⟨v, y⟩ hq hv
  obtain ⟨hy, hsy, hci⟩ := hq
  have hyQ := hs'Q y hy hsy
  obtain ⟨T', hT'⟩ := hlin ⟨s' y, hyQ⟩
  have hTv : T (v, y) = T' v := by
    simp only [T]
    conv_rhs => rw [← B.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hci i hyQ T' hT', B.repr_apply_apply]
  obtain ⟨k, hk⟩ := h.exists_smul_norm v
  have hvε : ‖v‖ ≤ ε := (mem_ball_zero_iff.1 hv).le
  have h1 : f (‖v‖ • v₀, y) = s' y • σ (‖v‖ • v₀, y) := by
    rw [hfs _ y (norm_nonneg v) hvε hy]
    exact hP.smul_eq (z := (‖v‖, y)) (norm_nonneg v) hsy.symm
  have h2 : T' v = conjElement ⟨s' y, hyQ⟩ k • ‖v‖ • v₀ := by
    conv_lhs => rw [← hk, smul_comm k, map_smul, hT']
    rw [smul_comm (conjElement _ k)]
  change f (v, y) = s' y • σ (T (v, y), y)
  rw [hTv, h2, hσ.smul, smul_smul, coe_conjElement, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
    one_mul, mul_smul, ← h1, ← hf.smul, hk]

omit [T2Space N] [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] [FiniteDimensional ℝ EG]
  [I.Boundaryless] [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℝ V]
  [ContinuousSMul K V] [ContinuousSMul G N] [FiniteDimensional ℝ E] [ChartedSpace HG G]
  [ChartedSpace HN N] [NormedSpace ℝ E] in
/-- Equivariant maps that agree on the ray through `v₀` agree. -/
theorem IsSliceMap.eq_of_ray (h : IsSphereRep K H v₀) {f' : V × E → N} (hf : IsSliceMap K σ f)
    (hf' : IsSliceMap K σ f') {v : V} {y : E} (hff' : f' (‖v‖ • v₀, y) = f (‖v‖ • v₀, y)) :
    f' (v, y) = f (v, y) := by
  obtain ⟨k, hk⟩ := h.exists_smul_norm v
  rw [← hk, hf.smul, hf'.smul, hff']

/-- **Smoothing near the boundary of the orbit space.** Let `f` be smooth on the open set `U`, let
`C ⊆ U` be closed, let `L` be a compact subset of the open set `W`, and let `b > 0`. If the
conjugations are linear, there is a map `f'` that agrees with `f` for `‖v‖ ≥ b` and for `y` off a
compact subset `J` of `W`, and which is smooth on a neighbourhood of `C` and `0 × L`. -/
theorem IsSliceMap.exists_smooth (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ)
    (hf : IsSliceMap K σ f) (hlin : HasLinearConjugations K H v₀) {U : Set (V × E)}
    (hU : IsOpen U) (hfU : ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f U) {C : Set (V × E)} (hC : IsClosed C)
    (hCU : C ⊆ U) {L W : Set E} (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W) {b : ℝ}
    (hb : 0 < b) :
    ∃ f', IsSliceMap K σ f' ∧
      (∃ J ⊆ W, IsCompact J ∧ ∀ v y, (b ≤ ‖v‖ ∨ y ∉ J) → f' (v, y) = f (v, y)) ∧
      ∃ U', IsOpen U' ∧ C ⊆ U' ∧ (∀ y ∈ L, ((0 : V), y) ∈ U') ∧
        ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f' U' := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨J₀, hJ₀, hLJ₀, hJ₀W⟩ := exists_compact_between hL hW hLW
  -- First step: a homogeneous map near `A`.
  let A : Set E := J₀ ∩ {y | ((0 : V), y) ∈ C}
  have hA : IsCompact A := hJ₀.inter_right (hC.preimage (Continuous.prodMk_right _))
  obtain ⟨f₁, hf₁, hf₁U, ⟨J₁, hJ₁W, hJ₁, hf₁f⟩, UA, hUA, hAUA, ε, hε, n, hnQ, hn, hf₁n⟩ :=
    hf.exists_homogeneous h hσ hU hfU hA (fun y hy ↦ hCU hy.2) hW
      (inter_subset_left.trans hJ₀W) hb
  obtain ⟨A', hA', hAA', hA'U⟩ := exists_compact_between hA hUA hAUA
  obtain ⟨ρ, hρ, hρb, hρε, hρC⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ b ∧ ρ ≤ ε ∧
      ∀ v y, (v, y) ∈ C → ‖v‖ ≤ ρ → y ∈ J₀ → y ∈ interior A' := by
    obtain ⟨O, O', hO, -, h0O, hJO', hOO'⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : V))) (hJ₀.diff (isOpen_interior (s := A'))) hC.isOpen_compl
      (by
        rintro ⟨v, y⟩ ⟨hv, hy⟩ hvy
        obtain rfl : v = 0 := hv
        exact hy.2 (hAA' ⟨hy.1, hvy⟩))
    obtain ⟨c, hc, hcO⟩ := Metric.isOpen_iff.1 hO 0 (h0O rfl)
    refine ⟨min (c / 2) (min b ε), by positivity, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), fun v y hvy hv hy ↦ ?_⟩
    by_contra hyA
    refine hOO' (mk_mem_prod (hcO (mem_ball_zero_iff.2 ?_)) (hJO' ⟨hy, hyA⟩)) hvy
    linarith [hv.trans (min_le_left _ _)]
  -- The family along rays.
  obtain ⟨g₁, hg₁, hg₁f⟩ := hf₁.exists_isRay h hσ
  let g₂ : ℝ × E → G := fun z ↦ if 0 ≤ z.1 ∧ z.1 ≤ ε ∧ z.2 ∈ UA then n z.2 else g₁ z
  have hg₂n : ∀ r y, 0 ≤ r → r ≤ ε → y ∈ UA → g₂ (r, y) = n y := fun r y h1 h2 h3 ↦
    ite_eq_left ⟨h1, h2, h3⟩
  have hg₂f : ∀ r y, 0 ≤ r → f₁ (r • v₀, y) = g₂ (r, y) • σ (r • v₀, y) := by
    intro r y hr
    by_cases h1 : r ≤ ε ∧ y ∈ UA
    · rw [hg₂n r y hr h1.1 h1.2, hf₁n r y hr h1.1 h1.2]
    · rw [show g₂ (r, y) = g₁ (r, y) from ite_eq_right fun h' ↦ h1 h'.2, hg₁f r y hr]
  have hg₂ : IsRay H K (fun z : ℝ × E ↦ σ (z.1 • v₀, z.2)) g₂ := by
    refine ⟨fun r hr y ↦ ?_, fun y ↦ ?_, ?_⟩
    · by_cases h1 : r ≤ ε ∧ y ∈ UA
      · rw [hg₂n r y hr h1.1 h1.2]
        exact (hnQ y h1.2).1
      · rw [show g₂ (r, y) = g₁ (r, y) from ite_eq_right fun h' ↦ h1 h'.2]
        exact hg₁.mem r hr y
    · by_cases h1 : y ∈ UA
      · rw [hg₂n 0 y le_rfl hε.le h1]
        exact (hnQ y h1).2
      · rw [show g₂ (0, y) = g₁ (0, y) from ite_eq_right fun h' ↦ h1 h'.2.2]
        exact hg₁.mem_zero y
    · have h1 : Continuous fun z : ℝ × E ↦ f₁ (z.1 • v₀, z.2) :=
        hf₁.continuous.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)
      exact h1.continuousOn.congr fun z hz ↦ (hg₂f z.1 z.2 hz).symm
  -- Second step: a smooth family near `L`.
  have hP := h.isRayBase hσ
  obtain ⟨g₃, hg₃, ⟨J₂, hJ₂J₀, hJ₂, hg₃g₂⟩, UL, hUL, hLUL, ρ', hρ', s, hsQ, hs, hg₃s⟩ :=
    hg₂.exists_smooth I hP hL isOpen_interior hLJ₀ hρ hA'.isClosed hUA
      (inter_subset_left.trans hA'U)
      (fun y hy r hr hrρ ↦ by
        rw [hg₂n r y hr (hrρ.trans hρε) hy, hg₂n 0 y le_rfl hε.le hy])
      (fun y hy ↦ (hn y hy).congr (by
        filter_upwards [hUA.mem_nhds hy] with y' hy'
        rw [hg₂n 0 y' le_rfl hε.le hy']))
  obtain ⟨f₂, hf₂, hf₂g⟩ := hg₃.exists_isSliceMap h hσ
  have hf₂f₁ : ∀ v y, (ρ ≤ ‖v‖ ∨ y ∉ J₂ ∨ y ∈ A') → f₂ (v, y) = f₁ (v, y) := by
    intro v y hvy
    refine hf₁.eq_of_ray h hf₂ ?_
    rw [hf₂g _ y (norm_nonneg v), hg₂f _ y (norm_nonneg v)]
    exact hP.smul_eq (z := (‖v‖, y)) (norm_nonneg v) (hg₃g₂ _ y (norm_nonneg v) hvy)
  have hsmooth : ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f₂ (Metric.ball 0 ρ' ×ˢ UL) := by
    refine hf₂.contMDiffOn_of_homogeneous h hσ hlin hUL hsQ hs fun r y hr hr' hy ↦ ?_
    rw [hf₂g r y hr]
    exact hP.smul_eq (z := (r, y)) hr (hg₃s r y hr hr' hy)
  let R : Set (V × E) := {q | ρ < ‖q.1‖} ∪ {q | q.2 ∉ J₂} ∪ {q | q.2 ∈ interior A'}
  have hR : IsOpen R := ((isOpen_lt continuous_const continuous_fst.norm).union
    (hJ₂.isClosed.isOpen_compl.preimage continuous_snd)).union
    (isOpen_interior.preimage continuous_snd)
  refine ⟨f₂, hf₂, ⟨J₁ ∪ J₂, union_subset hJ₁W (hJ₂J₀.trans (interior_subset.trans hJ₀W)),
    hJ₁.union hJ₂, fun v y hvy ↦ ?_⟩, (U ∩ R) ∪ (Metric.ball 0 ρ' ×ˢ UL),
    (hU.inter hR).union (Metric.isOpen_ball.prod hUL), fun q hq ↦ Or.inl ⟨hCU hq, ?_⟩,
    fun y hy ↦ Or.inr ⟨Metric.mem_ball_self hρ', hLUL hy⟩, ?_⟩
  · rw [hf₂f₁ v y, hf₁f v y]
    · exact hvy.imp_right fun h' h'' ↦ h' (Or.inl h'')
    · exact hvy.imp hρb.trans fun h' ↦ Or.inl fun h'' ↦ h' (Or.inr h'')
  · by_cases h1 : ρ < ‖q.1‖
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : q.2 ∈ J₂
      · exact Or.inr (hρC q.1 q.2 hq (not_lt.1 h1) (interior_subset (hJ₂J₀ h2)))
      · exact Or.inl (Or.inr h2)
  · refine ContMDiffOn.union_of_isOpen ?_ hsmooth (hU.inter hR) (Metric.isOpen_ball.prod hUL)
    refine (hf₁U.mono inter_subset_left).congr fun q hq ↦ hf₂f₁ q.1 q.2 ?_
    rcases hq.2 with (h1 | h1) | h1
    · exact Or.inl (show ρ < ‖q.1‖ from h1).le
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (interior_subset h1))

end TopComb
