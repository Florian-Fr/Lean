module

public import TopComb.TransformationGroups.SmoothSpecial.BoundaryStep

/-!
# Smoothing of equivariant maps in the interior of the orbit space

Let `σ : V × E → N` be a product slice. The property `TopComb.IsSmoothableSlice` says that every
`K`-equivariant map `V × E → N` over the orbit space can be changed near a compact subset of
`0 × E` to a map that is smooth there, without a loss of smoothness elsewhere. It holds if `K` acts
transitively on the unit sphere of `V` with linear conjugations
(`TopComb.IsSphereRep.isSmoothableSlice`), and it holds for `V = 0`
(`TopComb.IsProductSlice.isSmoothableSlice_of_subsingleton`). In the second case the map is
`y ↦ g(y) σ(0, y)` with a map `y ↦ g(y)K` into `N(K)/K`, and the statement is the relative smooth
approximation of maps into this homogeneous space (Section VI.6 of G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972).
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

variable (IN K σ) in
/-- **Slices with smooth approximation.** Every equivariant map `f` over the coordinates of the
slice, smooth on the neighbourhood `U` of the closed set `C`, can be changed over a compact subset
`J` of `W` and for `‖v‖ < b` to a map that is smooth on a neighbourhood of `C` and `0 × L`, where
`L` is a given compact subset of the open set `W`. -/
def IsSmoothableSlice : Prop :=
  ∀ f : V × E → N, IsSliceMap K σ f → ∀ U : Set (V × E), IsOpen U →
    ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f U → ∀ C : Set (V × E), IsClosed C → C ⊆ U →
    ∀ L W : Set E, IsCompact L → IsOpen W → L ⊆ W → ∀ b : ℝ, 0 < b →
    ∃ f' : V × E → N, IsSliceMap K σ f' ∧
      (∃ J ⊆ W, IsCompact J ∧ ∀ v y, (b ≤ ‖v‖ ∨ y ∉ J) → f' (v, y) = f (v, y)) ∧
      ∃ U', IsOpen U' ∧ C ⊆ U' ∧ (∀ y ∈ L, ((0 : V), y) ∈ U') ∧
        ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f' U'

variable [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] [T2Space N] [FiniteDimensional ℝ EG]
  [I.Boundaryless] [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℝ V]
  [SMulCommClass K ℝ V] [ContinuousSMul K V] [ContinuousSMul G N] [FiniteDimensional ℝ E]

/-- **Smooth approximation near the boundary of the orbit space.** -/
theorem IsSphereRep.isSmoothableSlice (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ)
    (hlin : HasLinearConjugations K H v₀) : IsSmoothableSlice IN K σ :=
  fun _ hf _ hU hfU _ hC hCU _ _ hL hW hLW _ hb ↦
    hf.exists_smooth h hσ hlin hU hfU hC hCU hL hW hLW hb

omit [T2Space N] [FiniteDimensional ℝ V] [SMulCommClass K ℝ V] [ContinuousSMul K V]
  [ContinuousSMul G N] in
/-- **Smooth approximation in the interior of the orbit space.** -/
theorem IsProductSlice.isSmoothableSlice_of_subsingleton [Subsingleton V]
    (hK : IsClosed (K : Set G)) (hσ : IsProductSlice I IN K σ) : IsSmoothableSlice IN K σ := by
  classical
  intro f hf U hU hfU C hC hCU L W hL hW hLW b hb
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hV : ∀ v : V, v = 0 := fun v ↦ Subsingleton.elim _ _
  choose g hg using hf.exists_eq
  let i : E → V × E := fun y ↦ (0, y)
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  let s : E → G := fun y ↦ g (i y)
  have hs : ∀ y, f (i y) = s y • σ (i y) := fun y ↦ hg (i y)
  have hNc := Subgroup.isClosed_normalizer hK
  have hsN : ∀ y, s y ∈ Subgroup.normalizer (K : Set G) := fun y ↦
    IsSliceMap.mem_normalizer_zero hK hσ hf.smul (hs y)
  -- The class of `s(y)` is a function of `f(0, y)`.
  have hlift : ∀ y₀, ∃ U₁ : Set N, IsOpen U₁ ∧ f (i y₀) ∈ U₁ ∧ ∃ a : N → G,
      ContMDiffOn IN I ∞ a U₁ ∧ ∀ y, f (i y) ∈ U₁ → (a (f (i y)) : G ⧸ K) = s y := by
    intro y₀
    obtain ⟨U₁, hU₁, hpU₁, a, q, -, -, ha, -, haq⟩ := hσ.exists_lift (s y₀) (i y₀)
    rw [← hs] at hpU₁
    refine ⟨U₁, hU₁, hpU₁, a, ha, fun y hy ↦ ?_⟩
    have h1 : ((s y)⁻¹ * a (f (i y))) • σ ((q (f (i y))).1, (q (f (i y))).2) = σ (0, y) := by
      change ((s y)⁻¹ * a (f (i y))) • σ (q (f (i y))) = σ (i y)
      rw [mul_smul, haq _ hy, hs, inv_smul_smul]
    obtain ⟨k, hk, -, -⟩ := hσ.snd_eq h1
    exact (QuotientGroup.eq.2 (hk ▸ k.2)).symm
  have hsc : Continuous fun y ↦ (s y : G ⧸ K) := by
    refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
    obtain ⟨U₁, hU₁, hpU₁, a, ha, has⟩ := hlift y₀
    have h1 : ContinuousAt (fun y ↦ f (i y)) y₀ := (hf.continuous.comp hi.continuous).continuousAt
    have h2 : ContinuousAt (fun y ↦ (a (f (i y)) : G ⧸ K)) y₀ :=
      QuotientGroup.continuous_mk.continuousAt.comp
        (ContinuousAt.comp (f := fun y ↦ f (i y)) (ha.continuousOn.continuousAt
          (hU₁.mem_nhds hpU₁)) h1)
    refine h2.congr ?_
    filter_upwards [h1.preimage_mem_nhds (hU₁.mem_nhds hpU₁)] with y hy using has y hy
  let U₀ : Set E := i ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage hi.continuous
  have hfi : ∀ y ∈ U₀, ContMDiffAt 𝓘(ℝ, E) IN ∞ (fun y ↦ f (i y)) y := fun y hy ↦
    ContMDiffAt.comp y (hfU.contMDiffAt (hU.mem_nhds hy)) hi.contMDiff.contMDiffAt
  have hsm : ∀ y ∈ U₀, SmoothModAt I K s y := by
    intro y₀ hy₀
    obtain ⟨U₁, hU₁, hpU₁, a, ha, has⟩ := hlift y₀
    refine ⟨fun y ↦ a (f (i y)), ContMDiffAt.comp y₀ (ha.contMDiffAt (hU₁.mem_nhds hpU₁))
      (hfi y₀ hy₀), ?_⟩
    filter_upwards [(hfi y₀ hy₀).continuousAt.preimage_mem_nhds (hU₁.mem_nhds hpU₁)] with y hy
      using has y hy
  -- The homotopy to a smooth map.
  obtain ⟨A₁, hA₁, hCA₁, hA₁U⟩ := normal_exists_closure_subset (hC.preimage hi.continuous) hU₀
    fun y hy ↦ hCU hy
  obtain ⟨Γ, hΓQ, hΓc, hΓ0, hΓA, hΓ1⟩ := exists_smoothMod_homotopy (I := I) hK hNc
    Subgroup.le_normalizer hW (s := s) (fun y _ ↦ hsN y) hsc.continuousOn isClosed_closure hU₀
    (fun y hy ↦ hA₁U hy.1) fun y hy ↦ hsm y hy.1
  obtain ⟨J, hJ, hLJ, hJW⟩ := exists_compact_between hL hW hLW
  obtain ⟨J', hJ', hLJ', hJ'J⟩ := exists_compact_between hL isOpen_interior hLJ
  obtain ⟨c, hcs, hc1, -⟩ := exists_tsupport_one_of_isOpen_isClosed isOpen_interior
    (hJ.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hJ.isClosed))
    hJ'.isClosed hJ'J
  have hc0 : ∀ y ∉ interior J, c y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hcs h')
  let s₁ : E → G := fun y ↦ if y ∈ W then Γ (c y) y else s y
  have hs₁W : ∀ y ∈ W, s₁ y = Γ (c y) y := fun y hy ↦ ite_eq_left hy
  have hs₁N : ∀ y, s₁ y ∈ Subgroup.normalizer (K : Set G) := fun y ↦ by
    by_cases hy : y ∈ W
    · rw [hs₁W y hy]
      exact hΓQ _ y hy
    · rw [show s₁ y = s y from ite_eq_right hy]
      exact hsN y
  have hs₁s : ∀ y, (y ∉ interior J ∨ y ∈ closure A₁) → (s₁ y : G ⧸ K) = s y := by
    intro y hy
    by_cases hyW : y ∈ W
    · rw [hs₁W y hyW]
      rcases hy with hy | hy
      · rw [hc0 y hy, hΓ0 y hyW]
      · exact hΓA _ y ⟨hy, hyW⟩
    · rw [show s₁ y = s y from ite_eq_right hyW]
  have hs₁c : Continuous fun y ↦ (s₁ y : G ⧸ K) := by
    refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
    by_cases hy₀ : y₀ ∈ W
    · have h1 : ContinuousAt (fun y ↦ (Γ (c y) y : G ⧸ K)) y₀ :=
        ContinuousAt.comp (f := fun y ↦ (c y, y)) (x := y₀)
          (hΓc.continuousAt ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _, hy₀⟩))
          (c.continuous.prodMk continuous_id).continuousAt
      refine h1.congr ?_
      filter_upwards [hW.mem_nhds hy₀] with y hy
      rw [hs₁W y hy]
    · refine hsc.continuousAt.congr ?_
      filter_upwards [hJ.isClosed.isOpen_compl.mem_nhds fun h' ↦ hy₀ (hJW h')] with y hy
      exact (hs₁s y (Or.inl fun h' ↦ hy (interior_subset h'))).symm
  -- The class of `s₁(y)` determines the value of the map.
  have hKσ : ∀ y (a b : G), (a : G ⧸ K) = b → a • σ (i y) = b • σ (i y) := by
    intro y a b hab
    have h1 := hσ.smul ⟨a⁻¹ * b, QuotientGroup.eq.1 hab⟩ 0 y
    rw [smul_zero] at h1
    change a • σ ((0 : V), y) = b • σ (0, y)
    conv_lhs => rw [h1]
    rw [smul_smul, mul_inv_cancel_left]
  have hloc : ∀ q : V × E, q = i q.2 := fun q ↦ Prod.ext (hV q.1) rfl
  have hquot : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ K) :=
    QuotientGroup.isOpenQuotientMap_mk
  refine ⟨fun q ↦ s₁ q.2 • σ (i q.2), ⟨?_, fun k v y ↦ ?_, fun q ↦ ⟨s₁ q.2, ?_⟩⟩,
    ⟨J, hJW, hJ, fun v y hvy ↦ ?_⟩, (U ∩ Prod.snd ⁻¹' A₁) ∪ Prod.snd ⁻¹' interior J',
    (hU.inter (hA₁.preimage continuous_snd)).union (isOpen_interior.preimage continuous_snd),
    fun q hq ↦ Or.inl ⟨hCU hq, hCA₁ ?_⟩, fun y hy ↦ Or.inr (hLJ' hy), ?_⟩
  · -- Continuity, by local lifts of the class.
    let F : (G ⧸ K) × E → N := fun p ↦ p.1.out • σ (i p.2)
    have hF : Continuous F := by
      have h1 : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ K) (id : E → E)) :=
        hquot.prodMap IsOpenQuotientMap.id
      refine h1.isQuotientMap.continuous_iff.2 ?_
      have h2 : Continuous fun p : G × E ↦ p.1 • σ (i p.2) :=
        (hσ.contMDiff_smul.continuous).comp
          (continuous_fst.prodMk (hi.continuous.comp continuous_snd))
      refine h2.congr fun p ↦ hKσ p.2 _ _ ?_
      exact (QuotientGroup.out_eq' _).symm
    refine (hF.comp ((hs₁c.comp continuous_snd).prodMk continuous_snd)).congr fun q ↦ ?_
    exact hKσ q.2 _ _ (QuotientGroup.out_eq' _)
  · change s₁ y • σ (i y) = (k : G) • s₁ y • σ (i y)
    rw [smul_smul]
    refine hKσ y _ _ (QuotientGroup.eq.2 ?_)
    have h1 := (Subgroup.mem_normalizer_iff.1 (inv_mem (hs₁N y)) k).1 k.2
    rwa [inv_inv, mul_assoc] at h1
  · rw [← hloc q]
  · have h1 : y ∉ J := hvy.resolve_left fun h' ↦ by
      rw [hV v, norm_zero] at h'
      exact absurd h' (not_le.2 hb)
    change s₁ y • σ (i y) = f (v, y)
    rw [hloc (v, y), hs]
    exact hKσ y _ _ (hs₁s y (Or.inl fun h' ↦ h1 (interior_subset h')))
  · change i q.2 ∈ C
    rwa [← hloc q]
  · refine ContMDiffOn.union_of_isOpen ?_ ?_ (hU.inter (hA₁.preimage continuous_snd))
      (isOpen_interior.preimage continuous_snd)
    · refine (hfU.mono inter_subset_left).congr fun q hq ↦ ?_
      conv_rhs => rw [hloc q, hs]
      exact hKσ q.2 _ _ (hs₁s q.2 (Or.inr (subset_closure hq.2)))
    · intro q hq
      have hqW : q.2 ∈ W := hJW (interior_subset (hJ'J (interior_subset hq)))
      obtain ⟨s', hs', hss'⟩ := hΓ1 q.2 hqW
      refine ContMDiffAt.contMDiffWithinAt ?_
      have h1 : ContMDiffAt 𝓘(ℝ, V × E) IN ∞ (fun q : V × E ↦ s' q.2 • σ (i q.2)) q := by
        have h2 : ContMDiffAt 𝓘(ℝ, V × E) I ∞ (fun q : V × E ↦ s' q.2) q :=
          ContMDiffAt.comp (g := s') q hs' contDiff_snd.contMDiff.contMDiffAt
        exact ContMDiffAt.comp (g := fun p : G × (V × E) ↦ p.1 • σ p.2) q
          hσ.contMDiff_smul.contMDiffAt
          (h2.prodMk (hi.comp contDiff_snd).contMDiff.contMDiffAt)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hq), continuous_snd.continuousAt.eventually hss'] with q' h2 h3
      have h4 : q'.2 ∈ J' := interior_subset h2
      refine hKσ q'.2 _ _ ?_
      rw [hs₁W q'.2 (hJW (interior_subset (hJ'J h4))), h3, show c q'.2 = 1 from hc1 h4]

end TopComb
