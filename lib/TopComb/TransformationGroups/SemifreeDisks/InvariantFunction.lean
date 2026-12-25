module

public import TopComb.TransformationGroups.SemifreeDisks.BallChart

/-!
# An invariant function adapted to the fixed disk

Let the fixed point set of a smooth circle action in the compact set `q ≤ 1` be a disk
(`FixedDisk`). There is a smooth invariant function `ψ` with the same sublevel set `ψ ≤ 1` that is
the square of the norm in the linear chart at the centre of the disk, for which a small ball about
the centre is a sublevel set, and that has no further critical points on the disk and on the level
`ψ = 1` (`FixedDisk.exists_adapted_function`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry.Topology.Morse

namespace TopComb.SemifreeDisks

/-- **The average of a function** over a compact Lie group lies between the bounds of the function
on the orbits. -/
theorem exists_invariant_average {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [MulAction G N]
    [LieGroup I ∞ G] [CompactSpace G] [T2Space G] [ContMDiffSMul I J ∞ G N] {f : N → ℝ}
    (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
    ∃ ψ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ (g : G) x, ψ (g • x) = ψ x) ∧
      ∀ x c d, (∀ g : G, f (g • x) ∈ Icc c d) → ψ x ∈ Icc c d := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have h1 : ContMDiff (J.prod I) 𝓘(ℝ, ℝ) ∞ (uncurry fun (x : N) (g : G) ↦ f (g • x)) :=
    hf.comp ((contMDiff_smul (I := I) (I' := J) (n := ∞)).comp
      (contMDiff_snd.prodMk contMDiff_fst))
  refine ⟨fun x ↦ ∫ g, f (g • x) ∂haarProb G, contMDiff_integral_haar (n := ⊤) h1,
    fun h x ↦ ?_, fun x c d hx ↦ ?_⟩
  · simp only [← mul_smul]
    exact integral_mul_right_eq_self (fun g ↦ f (g • x)) h
  · refine (convex_Icc c d).integral_mem isClosed_Icc (ae_of_all _ hx) ?_
    have h2 : Continuous fun g : G ↦ f (g • x) :=
      h1.continuous.comp (Continuous.prodMk continuous_const continuous_id)
    exact h2.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A critical point of a function is a critical point of its affine functions. -/
theorem _root_.DifferentialGeometry.Topology.Morse.IsCriticalPointAt.of_eventuallyEq_affine
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {f g : N → ℝ} {x : N}
    (hg : IsCriticalPointAt J g x) (hgd : MDifferentiableAt J 𝓘(ℝ, ℝ) g x) {a b : ℝ}
    (hfg : f =ᶠ[𝓝 x] fun y ↦ a + b * g y) : IsCriticalPointAt J f x := by
  have h2 : HasMFDerivAt J 𝓘(ℝ, ℝ) g x (0 : E →L[ℝ] ℝ) := by
    have := hgd.hasMFDerivAt
    rwa [show mfderiv J 𝓘(ℝ, ℝ) g x = 0 from hg] at this
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ a + b * s) (g x)
      (ContinuousLinearMap.toSpanSingleton ℝ b) := by
    have : HasDerivAt (fun s : ℝ ↦ a + b * s) b (g x) := by
      simpa using ((hasDerivAt_id (g x)).const_mul b).const_add a
    exact this.hasFDerivAt.hasMFDerivAt
  have h4 : HasMFDerivAt J 𝓘(ℝ, ℝ) f x (0 : E →L[ℝ] ℝ) := by
    refine ((h3.comp x h2).congr_of_eventuallyEq hfg).congr_mfderiv ?_
    ext u
    change tangentSpaceCast 𝓘(ℝ, ℝ) (a + b * g x) (f x) ((0 : ℝ) • b) = 0
    rw [zero_smul]
    exact map_zero _
  exact isCriticalPointAt_iff.1 h4.mfderiv

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]
  {q : N → ℝ} {Ω : Set U} {j : U → N}

/-- A smooth local retraction of the manifold onto the parameter space of the disk. -/
theorem FixedDisk.exists_local_coordinates (h : FixedDisk J q Ω j) {y : U}
    (hy : y ∈ closedBall (0 : U) 1) :
    ∃ (p : N → U) (O : Set N), IsOpen O ∧ j y ∈ O ∧ ContMDiffOn J 𝓘(ℝ, U) ∞ p O ∧
      ∀ x ∈ O, ∀ z ∈ closedBall (0 : U) 1, j z = x → p x = z := by
  obtain ⟨V, _, _, _, _, _, _, -, -, χ, hχ⟩ := exists_orthogonal_chart J (h.fixed hy)
  obtain ⟨ℓ, S, hS, h0S, hℓ, -, hℓ'⟩ := h.exists_left_inverse hy hχ
  obtain ⟨S', hS', hS'o, h0S'⟩ := _root_.eventually_nhds_iff.1 hℓ'
  refine ⟨fun x ↦ ℓ (χ x), χ.source ∩ χ ⁻¹' (S ∩ S'),
    χ.continuousOn.isOpen_inter_preimage χ.open_source (hS.inter hS'o),
    ⟨hχ.mem_source, by rw [mem_preimage, hχ.map_eq]; exact ⟨h0S, h0S'⟩⟩,
    hℓ.contMDiffOn.comp (hχ.smooth.mono inter_subset_left) fun x hx ↦ hx.2.1,
    fun x hx z hz hzx ↦ ?_⟩
  exact hS' (χ x) hx.2.2 z hz (by rw [χ.left_inv hx.1, hzx])

variable [SigmaCompactSpace N]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction Circle V] [SMulCommClass Circle ℝ V]

/-- **The adapted function.** Let `χ` be the linear chart at the centre of the fixed disk, with
image the ball of radius `ρ`. For some `0 < ε < ε₁ < ρ` there is a smooth invariant function `ψ`
with `ψ = ‖χ‖²` on the ball of radius `ε₁`, such that `ψ ≤ ε²` only on the ball of radius `ε`, the
sublevel sets `ψ ≤ 1` and `q ≤ 1` and their boundaries agree, and `ψ` has no critical points on the
level `ψ = 1` and on the fixed points with values in `[ε², 1]`. -/
theorem FixedDisk.exists_adapted_function (h : FixedDisk J q Ω j)
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) {L : U →ₗᵢ[ℝ] V}
    {χ : OpenPartialHomeomorph N V} {ρ : ℝ} (hL : range L = fixedSubspace V) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hχ : IsOrthogonalChart J χ (j 0)) (hχt : χ.target = ball 0 ρ)
    (hχj : ∀ y, ‖y‖ < ρ → j y ∈ χ.source ∧ χ (j y) = L y) :
    ∃ (ε ε₁ : ℝ) (ψ : N → ℝ), 0 < ε ∧ ε < ε₁ ∧ ε₁ < ρ ∧ ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ (g : Circle) x, ψ (g • x) = ψ x) ∧ (∀ x ∈ χ.source, ‖χ x‖ < ε₁ → ψ x = ‖χ x‖ ^ 2) ∧
      (∀ x, ψ x ≤ ε ^ 2 → x ∈ χ.source ∧ ‖χ x‖ ≤ ε) ∧ (∀ x, ψ x ≤ 1 ↔ q x ≤ 1) ∧
      (∀ x, ψ x = 1 ↔ q x = 1) ∧ (∀ x, ψ x = 1 → ¬ IsCriticalPointAt J ψ x) ∧
      ∀ x, ψ x ∈ Icc (ε ^ 2) 1 → (∀ g : Circle, g • x = x) → ¬ IsCriticalPointAt J ψ x := by
  have hcont : ContinuousSMul Circle N :=
    ⟨(contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).continuous⟩
  have hqc : Continuous q := h.smooth.continuous
  have h0 : (0 : U) ∈ closedBall (0 : U) 1 := mem_closedBall_self zero_le_one
  have hball {y : U} (hy : ‖y‖ < ρ) : y ∈ closedBall (0 : U) 1 :=
    mem_closedBall_zero_iff.2 (hy.le.trans hρ1)
  have hq1 {y : U} (hy : ‖y‖ = 1) : q (j y) = 1 :=
    (h.le_one (mem_closedBall_zero_iff.2 hy.le)).eq_of_not_lt fun h1 ↦
      ((h.lt_one_iff (mem_closedBall_zero_iff.2 hy.le)).1 h1).ne hy
  obtain ⟨c, δ, k, hc, hδ, hk, hk0, hk1, hkpos⟩ := exists_radial_function h.isOpen h.subset
    h.contDiffOn (fun y hy ↦ (h.lt_one_iff (mem_closedBall_zero_iff.2 hy.le)).2 hy)
    (fun y hy ↦ hq1 hy) fun y hy ↦ h.radial_pos hy
  have hkd {y : U} (hy : y ∈ closedBall (0 : U) 1) : DifferentiableAt ℝ k y :=
    (hk.contDiffAt (h.isOpen.mem_nhds (h.subset hy))).differentiableAt (by simp)
  -- The radii.
  obtain ⟨ε₂, hε₂, hε₂ρ, hε₂h, hε₂q⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ ρ ∧ ε₂ ≤ 1 / 2 ∧
      ∀ v : V, ‖v‖ < ε₂ → q (χ.symm v) < 1 := by
    have h1 : ContinuousAt (fun w ↦ q (χ.symm w)) 0 :=
      hqc.continuousAt.comp (χ.continuousAt_symm hχ.zero_mem)
    have h2 : q (χ.symm 0) < 1 := by
      rw [hχ.symm_zero, h.lt_one_iff h0, norm_zero]
      exact one_pos
    obtain ⟨s, hs, hsq⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds h2))
    refine ⟨min s (min ρ (1 / 2)), by positivity, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), fun v hv ↦ hsq ?_⟩
    rw [dist_zero_right]
    exact hv.trans_le (min_le_left _ _)
  let ε₁ := ε₂ / 2
  let ε := ε₁ / 2
  have hε₁ : 0 < ε₁ := by positivity
  have hε : 0 < ε := by positivity
  have hεε₁ : ε < ε₁ := by simp only [ε]; linarith
  have hε₁₂ : ε₁ < ε₂ := by simp only [ε₁]; linarith
  let B : ℝ → Set N := fun s ↦ {x | x ∈ χ.source ∧ ‖χ x‖ ≤ s}
  have hBc {s : ℝ} (hs : s < ρ) : IsCompact (B s) := by
    have h1 : B s = χ.symm '' closedBall 0 s := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨χ x, mem_closedBall_zero_iff.2 h2, χ.left_inv h1⟩
      · rintro ⟨v, hv, rfl⟩
        have hvt : v ∈ χ.target := by
          rw [hχt, mem_ball_zero_iff]
          exact (mem_closedBall_zero_iff.1 hv).trans_lt hs
        exact ⟨χ.map_target hvt, by rw [χ.right_inv hvt]; exact mem_closedBall_zero_iff.1 hv⟩
    rw [h1]
    refine (isCompact_closedBall 0 s).image_of_continuousOn (χ.symm.continuousOn.mono ?_)
    change closedBall 0 s ⊆ χ.target
    rw [hχt]
    exact closedBall_subset_ball hs
  have hBG {s : ℝ} (g : Circle) (x : N) : g • x ∈ B s ↔ x ∈ B s := by
    have h1 (g : Circle) (x : N) (hx : x ∈ B s) : g • x ∈ B s :=
      ⟨hχ.smul_mem g x hx.1, by rw [hχ.map_smul g x hx.1, hiso]; exact hx.2⟩
    exact ⟨fun hx ↦ by simpa using h1 g⁻¹ _ hx, h1 g x⟩
  have hBcl : IsClosed (B ε₁) := (hBc (hε₁₂.trans_le hε₂ρ)).isClosed
  obtain ⟨δ', hδ', hδ'δ, hδ'c, hδ'B⟩ : ∃ δ' : ℝ, 0 < δ' ∧ 2 * δ' ≤ δ ∧ c * (2 * δ') ≤ 1 / 2 ∧
      ∀ x ∈ B ε₁, q x < 1 - δ' := by
    obtain ⟨x₁, hx₁, hmax⟩ := (hBc (hε₁₂.trans_le hε₂ρ)).exists_isMaxOn
      ⟨j 0, hχ.mem_source, by rw [hχ.map_eq, norm_zero]; exact hε₁.le⟩ hqc.continuousOn
    have h1 : q x₁ < 1 := by
      have := hε₂q (χ x₁) (hx₁.2.trans_lt hε₁₂)
      rwa [χ.left_inv hx₁.1] at this
    refine ⟨min ((1 - q x₁) / 2) (min (δ / 2) (1 / (4 * c))), ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · have : 0 < 1 - q x₁ := by linarith
      positivity
    · have := (min_le_right ((1 - q x₁) / 2) _).trans (min_le_left (δ / 2) (1 / (4 * c)))
      linarith
    · have h2 := (min_le_right ((1 - q x₁) / 2) _).trans (min_le_right (δ / 2) (1 / (4 * c)))
      calc c * (2 * min ((1 - q x₁) / 2) (min (δ / 2) (1 / (4 * c))))
          ≤ c * (2 * (1 / (4 * c))) := by gcongr
        _ = 1 / 2 := by field_simp; norm_num
    · have h2 : q x ≤ q x₁ := hmax hx
      have h3 := min_le_left ((1 - q x₁) / 2) (min (δ / 2) (1 / (4 * c)))
      linarith
  -- The points of the disk in the chart.
  have hdisk {x : N} {y : U} (hy : y ∈ closedBall (0 : U) 1) (hyx : j y = x) (hx : x ∈ χ.source)
      (hxε : ‖χ x‖ < ε₂) : ‖y‖ = ‖χ x‖ := by
    have h1 : χ x ∈ fixedSubspace V :=
      (hχ.fixed_iff hx).2 (hyx ▸ h.fixed hy)
    obtain ⟨y', hy'⟩ : χ x ∈ range L := hL ▸ h1
    have h2 : ‖y'‖ = ‖χ x‖ := by rw [← hy', L.norm_map]
    have h3 : ‖y'‖ < ρ := h2 ▸ hxε.trans_le hε₂ρ
    obtain ⟨h4, h5⟩ := hχj y' h3
    have h6 : j y' = x := χ.injOn h4 hx (h5.trans hy')
    rw [h.injOn hy (hball h3) (hyx.trans h6.symm), h2]
  -- The bounds of the radial function.
  have hkε {y : U} (hy : ‖y‖ < 1) (hyε : j y ∉ B ε₁) : k y ∈ Ioo (ε ^ 2) 1 := by
    have hyc := mem_closedBall_zero_iff.2 hy.le
    have h1 : ε₁ < ‖y‖ := by
      by_contra hn
      obtain ⟨h2, h3⟩ := hχj y ((not_lt.1 hn).trans_lt (hε₁₂.trans_le hε₂ρ))
      exact hyε ⟨h2, by rw [h3, L.norm_map]; exact not_lt.1 hn⟩
    have hy0 : 0 < ‖y‖ := hε₁.trans h1
    have hyne : y ≠ 0 := norm_pos_iff.1 hy0
    constructor
    · have h2 := lt_of_radial_pos (fun z hz ↦ hkd hz) hkpos hyc hyne (div_pos hε₁ hy0)
        ((div_lt_one hy0).2 h1)
      have h3 : ‖(ε₁ / ‖y‖) • y‖ = ε₁ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
      rw [hk0 _ (by rw [h3]; linarith), h3] at h2
      nlinarith
    · let z := ‖y‖⁻¹ • y
      have hz : ‖z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
      have h2 := lt_of_radial_pos (fun z hz ↦ hkd hz) hkpos (mem_closedBall_zero_iff.2 hz.le)
        (norm_pos_iff.1 (by rw [hz]; exact one_pos)) hy0 hy
      rw [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul, hk1 z (mem_closedBall_zero_iff.2 hz.le)
        (by rw [hq1 hz]; linarith), hq1 hz] at h2
      simpa using h2
  -- The function before averaging.
  let T : N → Set ℝ := fun x ↦ {s | (x ∈ B ε₁ → s = ‖χ x‖ ^ 2) ∧
    (1 - δ' ≤ q x → s = 1 + c * (q x - 1)) ∧
    (∀ y ∈ closedBall (0 : U) 1, j y = x → s = k y) ∧ (q x < 1 → x ∉ B ε → s ∈ Ioo (ε ^ 2) 1)}
  have hT (x : N) : Convex ℝ (T x) := by
    intro s hs t ht a b ha hb hab
    have hcomb (r : ℝ) : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun y hy hyx ↦ ?_, fun hx hx' ↦
      convex_Ioo _ _ (hs.2.2.2 hx hx') (ht.2.2.2 hx hx') ha hb hab⟩
    · change a * s + b * t = _
      rw [hs.1 hx, ht.1 hx, hcomb]
    · change a * s + b * t = _
      rw [hs.2.1 hx, ht.2.1 hx, hcomb]
    · change a * s + b * t = _
      rw [hs.2.2.1 y hy hyx, ht.2.2.1 y hy hyx, hcomb]
  have hloc (x : N) : ∃ O ∈ 𝓝 x, ∃ f : N → ℝ, ContMDiffOn J 𝓘(ℝ, ℝ) ∞ f O ∧
      ∀ x' ∈ O, f x' ∈ T x' := by
    by_cases hx : x ∈ B ε₁
    · refine ⟨(χ.source ∩ χ ⁻¹' ball 0 ε₂) ∩ {x | q x < 1 - δ'}, IsOpen.mem_nhds
        ((χ.continuousOn.isOpen_inter_preimage χ.open_source isOpen_ball).inter
          (isOpen_lt hqc continuous_const))
        ⟨⟨hx.1, mem_ball_zero_iff.2 (hx.2.trans_lt hε₁₂)⟩, hδ'B x hx⟩,
        fun x ↦ ‖χ x‖ ^ 2, ?_, ?_⟩
      · exact (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn
          (hχ.smooth.mono fun x hx ↦ hx.1.1)
      · rintro x' ⟨⟨h1, h2⟩, h3⟩
        have h2' : ‖χ x'‖ < ε₂ := mem_ball_zero_iff.1 h2
        refine ⟨fun _ ↦ rfl, fun h4 ↦ (not_lt.2 h4 h3).elim, fun y hy hyx ↦ ?_, fun _ h5 ↦ ?_⟩
        · have h4 := hdisk hy hyx h1 h2'
          rw [hk0 y (by rw [h4]; linarith), h4]
        · have h6 : ε < ‖χ x'‖ := by
            by_contra hn
            exact h5 ⟨h1, not_lt.1 hn⟩
          constructor
          · exact pow_lt_pow_left₀ h6 hε.le two_ne_zero
          · nlinarith [norm_nonneg (χ x')]
    by_cases hxq : 1 - δ' ≤ q x
    · refine ⟨(B ε₁)ᶜ ∩ {x | 1 - 2 * δ' < q x}, IsOpen.mem_nhds
        (hBcl.isOpen_compl.inter (isOpen_lt continuous_const hqc))
        ⟨hx, by change _ < _; linarith⟩, fun x ↦ 1 + c * (q x - 1), ?_, ?_⟩
      · exact (contMDiff_const.add (contMDiff_const.mul (h.smooth.sub contMDiff_const))).contMDiffOn
      · rintro x' ⟨h1, (h2 : 1 - 2 * δ' < q x')⟩
        refine ⟨fun h3 ↦ (h1 h3).elim, fun _ ↦ rfl, fun y hy hyx ↦ ?_, fun h3 _ ↦ ⟨?_, ?_⟩⟩
        · rw [hk1 y hy (by rw [hyx]; linarith), hyx]
        · have h4 : c * (1 - q x') ≤ c * (2 * δ') := by gcongr; linarith
          have h5 : ε < 1 / 2 := by linarith
          nlinarith
        · nlinarith
    have hxq' : q x < 1 - δ' := not_le.1 hxq
    have hO : IsOpen ((B ε₁)ᶜ ∩ {x | q x < 1 - δ'}) :=
      hBcl.isOpen_compl.inter (isOpen_lt hqc continuous_const)
    by_cases hxf : x ∈ freeSub N
    · refine ⟨((B ε₁)ᶜ ∩ {x | q x < 1 - δ'}) ∩ freeSub N,
        (hO.inter (isOpen_freeSub N)).mem_nhds ⟨⟨hx, hxq'⟩, hxf⟩, fun _ ↦ (ε ^ 2 + 1) / 2,
        contMDiffOn_const, ?_⟩
      rintro x' ⟨⟨h1, h2⟩, ⟨g, h3⟩⟩
      have h4 : ε ^ 2 < 1 := by nlinarith
      exact ⟨fun h5 ↦ (h1 h5).elim, fun h5 ↦ (not_lt.2 h5 h2).elim,
        fun y hy hyx ↦ (h3 (hyx ▸ h.fixed hy g)).elim, fun _ _ ↦ ⟨by linarith, by linarith⟩⟩
    · have hfx (g : Circle) : g • x = x := by
        by_contra hn
        exact hxf ⟨g, hn⟩
      obtain ⟨y, hy, rfl⟩ := (h.mem_iff x).1 ⟨hfx, by linarith⟩
      obtain ⟨p, O, hOo, hyO, hp, hpj⟩ := h.exists_local_coordinates hy
      have hpy : p (j y) = y := hpj _ hyO y hy rfl
      have hO₁ : IsOpen (O ∩ p ⁻¹' Ω) := hp.continuousOn.isOpen_inter_preimage hOo h.isOpen
      have hkp : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun x ↦ k (p x)) (O ∩ p ⁻¹' Ω) :=
        hk.contMDiffOn.comp (hp.mono inter_subset_left) fun x hx ↦ hx.2
      have hO₂ : IsOpen ((O ∩ p ⁻¹' Ω) ∩ (fun x ↦ k (p x)) ⁻¹' Ioo (ε ^ 2) 1) :=
        hkp.continuousOn.isOpen_inter_preimage hO₁ isOpen_Ioo
      refine ⟨((B ε₁)ᶜ ∩ {x | q x < 1 - δ'}) ∩
        ((O ∩ p ⁻¹' Ω) ∩ (fun x ↦ k (p x)) ⁻¹' Ioo (ε ^ 2) 1),
        (hO.inter hO₂).mem_nhds ⟨⟨hx, hxq'⟩, ⟨hyO, ?_⟩, ?_⟩, fun x ↦ k (p x),
        hkp.mono fun x hx ↦ hx.2.1, ?_⟩
      · rw [mem_preimage, hpy]
        exact h.subset hy
      · rw [mem_preimage, hpy]
        exact hkε ((h.lt_one_iff hy).1 (by linarith)) hx
      · rintro x' ⟨⟨h1, h2⟩, ⟨h3, -⟩, h4⟩
        exact ⟨fun h5 ↦ (h1 h5).elim, fun h5 ↦ (not_lt.2 h5 h2).elim,
          fun z hz hzx ↦ congrArg k (hpj x' h3 z hz hzx), fun _ _ ↦ h4⟩
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local J (n := ⊤) hT hloc
  have hfs : ContMDiff J 𝓘(ℝ, ℝ) ∞ f := f.contMDiff
  -- The average.
  obtain ⟨ψ, hψ, hψG, hψI⟩ := exists_invariant_average (𝓡 1) (G := Circle) hfs
  have hψeq {x : N} {s : ℝ} (hx : ∀ g : Circle, f (g • x) = s) : ψ x = s := by
    have := hψI x s s fun g ↦ by rw [hx g]; exact ⟨le_rfl, le_rfl⟩
    exact le_antisymm this.2 this.1
  have hψB {x : N} (hx : x ∈ B ε₁) : ψ x = ‖χ x‖ ^ 2 := hψeq fun g ↦ by
    rw [(hf (g • x)).1 ((hBG g x).2 hx), hχ.map_smul g x hx.1, hiso]
  have hψq {x : N} (hx : 1 - δ' ≤ q x) : ψ x = 1 + c * (q x - 1) := hψeq fun g ↦ by
    rw [(hf (g • x)).2.1 (by rwa [h.invariant]), h.invariant]
  have hψj {y : U} (hy : y ∈ closedBall (0 : U) 1) : ψ (j y) = k y := hψeq fun g ↦ by
    rw [h.fixed hy]
    exact (hf (j y)).2.2.1 y hy rfl
  have hψI' {x : N} (hx : q x < 1) (hx' : x ∉ B ε) : ψ x ∈ Ioo (ε ^ 2) 1 := by
    have h1 (g : Circle) : f (g • x) ∈ Ioo (ε ^ 2) 1 :=
      (hf (g • x)).2.2.2 (by rwa [h.invariant]) fun h2 ↦ hx' ((hBG g x).1 h2)
    have h2 : Continuous fun g : Circle ↦ f (g • x) :=
      hfs.continuous.comp (continuous_id.smul continuous_const)
    obtain ⟨g₁, -, hg₁⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := Circle))
      h2.continuousOn
    obtain ⟨g₂, -, hg₂⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle))
      h2.continuousOn
    have h3 := hψI x _ _ fun g ↦ ⟨hg₁ (mem_univ g), hg₂ (mem_univ g)⟩
    exact ⟨(h1 g₁).1.trans_le h3.1, h3.2.trans_lt (h1 g₂).2⟩
  have hε21 : ε ^ 2 < 1 := by nlinarith
  have hlt {x : N} (hx : q x < 1) : ψ x < 1 := by
    by_cases hx' : x ∈ B ε
    · rw [hψB ⟨hx'.1, hx'.2.trans hεε₁.le⟩]
      exact (pow_le_pow_left₀ (norm_nonneg _) hx'.2 2).trans_lt hε21
    · exact (hψI' hx hx').2
  have hge {x : N} (hx : 1 ≤ q x) : ψ x = 1 + c * (q x - 1) := hψq (by linarith)
  have heq (x : N) : ψ x = 1 ↔ q x = 1 := by
    constructor
    · intro h1
      rcases lt_or_ge (q x) 1 with h2 | h2
      · exact absurd h1 (hlt h2).ne
      · rw [hge h2] at h1
        have h3 : c * (q x - 1) = 0 := by linarith
        have := (mul_eq_zero.1 h3).resolve_left hc.ne'
        linarith
    · intro h1
      rw [hge h1.ge, h1]
      ring
  have hle (x : N) : ψ x ≤ 1 ↔ q x ≤ 1 := by
    constructor
    · intro h1
      by_contra h2
      rw [hge (not_le.1 h2).le] at h1
      nlinarith [not_le.1 h2]
    · intro h1
      rcases h1.lt_or_eq with h2 | h2
      · exact (hlt h2).le
      · exact ((heq x).2 h2).le
  refine ⟨ε, ε₁, ψ, hε, hεε₁, hε₁₂.trans_le hε₂ρ, hψ, hψG, fun x hx hx' ↦ hψB ⟨hx, hx'.le⟩,
    fun x hx ↦ ?_, hle, heq, fun x hx hcrit ↦ ?_, fun x hx hfx hcrit ↦ ?_⟩
  · by_contra hn
    rcases lt_or_ge (q x) 1 with h2 | h2
    · exact absurd (hψI' h2 hn).1 (not_lt.2 hx)
    · rw [hge h2] at hx
      nlinarith
  · have h1 := (heq x).1 hx
    refine h.regular x h1 (hcrit.of_eventuallyEq_affine (hψ.mdifferentiable (by simp) x)
      (a := 1 - c⁻¹) (b := c⁻¹) ?_)
    have h5 : ∀ᶠ x' in 𝓝 x, 1 - δ' < q x' :=
      hqc.continuousAt.eventually (lt_mem_nhds (by rw [h1]; linarith))
    filter_upwards [h5] with x' hx'
    rw [hψq hx'.le]
    field_simp
    ring
  · obtain ⟨y, hy, rfl⟩ := (h.mem_iff x).1 ⟨hfx, (hle x).1 hx.2⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      have h1 := hx.1
      rw [hψj hy, hk0 0 (by rw [norm_zero]; norm_num), norm_zero] at h1
      nlinarith
    have h1 : HasFDerivAt (fun z ↦ ψ (j z)) (0 : U →L[ℝ] ℝ) y := by
      have h2 := (hψ.mdifferentiable (by simp) (j y)).hasMFDerivAt
      rw [show mfderiv J 𝓘(ℝ, ℝ) ψ (j y) = 0 from hcrit] at h2
      have h3 := h2.comp y ((h.contMDiffAt hy).mdifferentiableAt (by simp)).hasMFDerivAt
      refine (hasMFDerivAt_iff_hasFDerivAt.1 h3).congr_fderiv ?_
      ext u
      rfl
    have h4 : HasDerivAt (fun s : ℝ ↦ ψ (j (s • y))) 0 1 := by
      have := hasDerivAt_ray h1.differentiableAt
      rwa [h1.fderiv] at this
    have h5 : HasDerivWithinAt (fun s : ℝ ↦ ψ (j (s • y))) (fderiv ℝ k y y) (Iio 1) 1 := by
      refine (hasDerivAt_ray (hkd hy)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
        rw [one_smul, hψj hy])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one' ℝ))]
        with s (hs : s < 1) hs0
      refine hψj ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (le_of_lt hs0)]
      exact (mul_le_mul hs.le (mem_closedBall_zero_iff.1 hy) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    have h6 := (uniqueDiffWithinAt_Iio (1 : ℝ)).eq_deriv _ h4.hasDerivWithinAt h5
    exact absurd h6 (hkpos y hy hy0).ne

end TopComb.SemifreeDisks
