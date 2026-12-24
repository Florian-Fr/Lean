module

public import TopComb.TransformationGroups.SmoothKnots.PhaseExtension
public import TauCeti.Topology.VectorBundle.DiscSphere
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Smooth functions with a given phase and regular zeros

Let `Φ : E → B` be a tube of a submanifold `Σ` of codimension two of a manifold `B`, where `E` is a
euclidean plane bundle, and `f : B - Σ → S¹` a map of degree `±1` on the unit circles of the fibres.

* `TopComb.exists_smooth_of_linear_phase`: a map `w₁ : B → ℂ` with zero set `Σ` that is a linear
  isometry on the fibres of `E` near `Σ` can be replaced by a smooth map with zero set `Σ` whose
  differential is onto at the points of `Σ`.
* `TopComb.exists_normalFunction`: there is a smooth map `w : B → ℂ` with zero set `Σ` whose
  differential is onto at the points of `Σ`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle Manifold TauCeti Module

open scoped ContDiff Manifold

namespace TopComb

/-- A differentiable map `ψ : ℂ → ℂ` with `ψ(0) = 0` and `|ψ(u)| ≥ c |u|` near `0`, `c > 0`, has an
injective differential at `0`. -/
theorem injective_of_le_norm {ψ : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ} (hD : HasFDerivAt ψ D 0) (h0 : ψ 0 = 0)
    {c : ℝ} (hc : 0 < c) (h : ∀ᶠ u in 𝓝 (0 : ℂ), c * ‖u‖ ≤ ‖ψ u‖) : Injective D := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hu0
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have h1 := hD.isLittleO
  have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), ‖ψ v - D v‖ ≤ c / 2 * ‖v‖ := by
    have := h1.bound (half_pos hc)
    simpa [h0] using this
  have h3 : Tendsto (fun t : ℝ ↦ (t : ℂ) * u) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ (t : ℂ) * u := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h4, h5⟩, ht⟩ := ((h3.eventually (h.and h2)).and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  have h6 : D ((t : ℂ) * u) = 0 := by
    rw [← Complex.real_smul, map_smul, hu, smul_zero]
  rw [h6, sub_zero] at h5
  have h7 : 0 < ‖(t : ℂ) * u‖ := norm_pos_iff.2 (mul_ne_zero (by exact_mod_cast ht0.ne') hu0)
  nlinarith

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {E : N → Type*} [TopologicalSpace (TotalSpace ℂ E)]
  [∀ y, NormedAddCommGroup (E y)] [∀ y, InnerProductSpace ℝ (E y)] [FiberBundle ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E IN]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B] [SigmaCompactSpace B]

omit [VectorBundle ℝ ℂ E] in
/-- The linear maps read in a trivialization are uniformly close near a point. -/
theorem eventually_norm_sub_le {L : ∀ y, E y ≃ₗᵢ[ℝ] ℂ}
    (hL : Continuous fun v : TotalSpace ℂ E ↦ L v.1 v.2) (e : Trivialization ℂ (π ℂ E))
    [e.IsLinear ℝ] {y₀ : N} (hy₀ : y₀ ∈ e.baseSet) :
    ∃ U : Set N, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ e.baseSet ∧ ∀ y ∈ U, ∀ u : ℂ,
      ‖L y₀ (e.symm y₀ u) - L y (e.symm y u)‖ ≤ 1 / 2 * ‖L y (e.symm y u)‖ := by
  let F : N × ℂ → ℂ := fun p ↦ L p.1 (e.symm p.1 p.2)
  have hF : ContinuousOn F (e.baseSet ×ˢ univ) := by
    refine (hL.comp_continuousOn (e.toOpenPartialHomeomorph.continuousOn_symm.mono
      fun p (hp : p ∈ e.baseSet ×ˢ univ) ↦ e.mem_target.2 hp.1)).congr fun p hp ↦ ?_
    simp only [F, Function.comp_apply]
    rw [← e.mk_symm hp.1]
  have hF₀ : ContinuousOn (fun p : N × ℂ ↦ F (y₀, p.2)) (e.baseSet ×ˢ univ) :=
    hF.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦ ⟨hy₀, mem_univ _⟩
  let O : Set (N × ℂ) := e.baseSet ×ˢ univ ∩
    {p | ‖F (y₀, p.2) - F p‖ - 1 / 2 * ‖F p‖ < 0}
  have hO : IsOpen O := ((hF₀.sub hF).norm.sub (continuousOn_const.mul
    hF.norm)).isOpen_inter_preimage (e.open_baseSet.prod isOpen_univ) isOpen_Iio
  have hsub : {y₀} ×ˢ Metric.sphere (0 : ℂ) 1 ⊆ O := by
    rintro ⟨y, u⟩ ⟨rfl, hu⟩
    refine ⟨⟨hy₀, mem_univ _⟩, ?_⟩
    have h1 : F (y, u) ≠ 0 := by
      simp only [F, ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
      intro h
      have h2 : u = 0 := by
        have h3 := e.apply_mk_symm hy₀ u
        rw [h] at h3
        have h4 := e.zeroSection ℝ hy₀
        exact congrArg Prod.snd (h3.symm.trans h4)
      simp [h2] at hu
    have h2 : 0 < ‖F (y, u)‖ := norm_pos_iff.2 h1
    change ‖F (y, u) - F (y, u)‖ - 1 / 2 * ‖F (y, u)‖ < 0
    rw [sub_self, norm_zero]
    linarith
  obtain ⟨U, V, hU, -, hyU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : ℂ) 1) hO hsub
  have hunit : ∀ y ∈ U, ∀ u : ℂ, ‖u‖ = 1 → ‖F (y₀, u) - F (y, u)‖ ≤ 1 / 2 * ‖F (y, u)‖ :=
    fun y hy u hu ↦ by
      have := (hUV (mk_mem_prod hy (hV (by simpa using hu)))).2
      exact (sub_neg.1 this).le
  refine ⟨U, hU, hyU rfl, fun y hy ↦ (hUV (mk_mem_prod hy
    (hV (show (1 : ℂ) ∈ _ by simp)))).1.1, fun y hy u ↦ ?_⟩
  have hsm : ∀ y ∈ e.baseSet, ∀ (t : ℝ) (u : ℂ), F (y, t • u) = t • F (y, u) := fun y hy t u ↦ by
    simp only [F]
    rw [← e.symmₗ_apply (R := ℝ) hy, map_smul, map_smul, e.symmₗ_apply hy]
  have hyb : y ∈ e.baseSet := (hUV (mk_mem_prod hy
    (hV (show (1 : ℂ) ∈ _ by simp)))).1.1
  by_cases hu : u = 0
  · have h1 : ∀ y ∈ e.baseSet, F (y, 0) = 0 := fun y hy ↦ by simpa using hsm y hy 0 0
    change ‖F (y₀, u) - F (y, u)‖ ≤ 1 / 2 * ‖F (y, u)‖
    rw [hu, h1 _ hy₀, h1 _ hyb]
    simp
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h1 := hunit y hy (‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm]; field_simp)
    rw [hsm _ hy₀, hsm _ hyb, ← smul_sub, norm_smul, norm_smul, norm_inv, norm_norm] at h1
    change ‖F (y₀, u) - F (y, u)‖ ≤ 1 / 2 * ‖F (y, u)‖
    have h2 : 0 < ‖u‖⁻¹ := inv_pos.2 hn
    refine le_of_mul_le_mul_left ?_ h2
    linarith

/-- **Smoothing a map that is linear in the fibres of a tube.** Let `Φ : E → B` be a tube of `Σ`
with inverse `Ψ` and let the map `w₁ : B → ℂ` have the zero set `Σ` and agree near the zero section
with a family `L` of linear isometries of the fibres. There is a smooth map `B → ℂ` with zero set
`Σ` and with differential onto at the points of `Σ`. -/
theorem exists_smooth_of_linear_phase [IsContinuousRiemannianBundle ℂ E]
    {Φ : TotalSpace ℂ E → B} {Ψ : B → TotalSpace ℂ E} (hΦ : IsOpenEmbedding Φ)
    (hΦs : ContMDiff (IN.prod 𝓘(ℝ, ℂ)) IB ∞ Φ)
    (hΨ : ContMDiffOn IB (IN.prod 𝓘(ℝ, ℂ)) ∞ Ψ (range Φ)) (hΨΦ : ∀ v, Ψ (Φ v) = v)
    {Z : Set B} (hZc : IsClosed Z) (hZ : ∀ v, Φ v ∈ Z ↔ v.2 = 0) (hZΦ : Z ⊆ range Φ)
    {L : ∀ y, E y ≃ₗᵢ[ℝ] ℂ} (hL : Continuous fun v : TotalSpace ℂ E ↦ L v.1 v.2) {w₁ : B → ℂ}
    (hw₁ : ContinuousOn w₁ Zᶜ) (h0 : ∀ b, w₁ b = 0 ↔ b ∈ Z)
    (hlin : ∀ v, ‖v.2‖ ≤ 1 / 2 → w₁ (Φ v) = L v.1 v.2) :
    ∃ w : B → ℂ, ContMDiff IB 𝓘(ℝ, ℂ) ∞ w ∧ (∀ b, w b = 0 ↔ b ∈ Z) ∧
      ∀ b ∈ Z, Surjective (mfderiv IB 𝓘(ℝ, ℂ) w b) := by
  let A : ∀ y₀ : N, ℂ ≃L[ℝ] ℂ := fun y₀ ↦
    ((trivializationAt ℂ E y₀).continuousLinearEquivAt ℝ y₀
      (FiberBundle.mem_baseSet_trivializationAt' y₀)).symm.trans (L y₀).toContinuousLinearEquiv
  have hA : ∀ y₀ u, A y₀ u = L y₀ ((trivializationAt ℂ E y₀).symm y₀ u) := fun y₀ u ↦ rfl
  have hnorm : Continuous fun v : TotalSpace ℂ E ↦ ‖v.2‖ := TauCeti.continuous_norm_bundle ℂ E
  obtain ⟨w, hw⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) IB
    (t := fun b ↦ Metric.closedBall (w₁ b) (1 / 2 * ‖w₁ b‖))
    (fun b ↦ convex_closedBall _ _) (by
      intro b
      by_cases hb : b ∈ Z
      · obtain ⟨v, rfl⟩ := hZΦ hb
        let e := trivializationAt ℂ E v.1
        have hve : v.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' v.1
        obtain ⟨U, hU, hvU, hUe, hUL⟩ := eventually_norm_sub_le hL e hve
        have h1 : IsOpen {v' : TotalSpace ℂ E | v'.1 ∈ U ∧ ‖v'.2‖ < 1 / 2} :=
          (hU.preimage (FiberBundle.continuous_proj ℂ E)).inter
            (isOpen_lt hnorm continuous_const)
        refine ⟨Φ '' {v' | v'.1 ∈ U ∧ ‖v'.2‖ < 1 / 2}, (hΦ.isOpenMap _ h1).mem_nhds
          ⟨v, ⟨hvU, by rw [(hZ v).1 hb]; simp⟩, rfl⟩, fun b ↦ A v.1 (e (Ψ b)).2, ?_, ?_⟩
        · refine (A v.1).contDiff.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
            ((e.contMDiffOn (IB := IN)).comp (hΨ.mono (image_subset_range _ _)) ?_))
          rintro _ ⟨v', hv', rfl⟩
          rw [mem_preimage, hΨΦ]
          exact e.mem_source.2 (hUe hv'.1)
        · rintro _ ⟨v', hv', rfl⟩
          change A v.1 (e (Ψ (Φ v'))).2 ∈ _
          rw [hΨΦ, mem_closedBall_iff_norm, hlin v' hv'.2.le]
          have h2 : e.symm v'.1 (e v').2 = v'.2 := e.symm_proj_apply v' (hUe hv'.1)
          have h3 := hUL v'.1 hv'.1 (e v').2
          rwa [h2] at h3
      · have h1 : ContinuousAt w₁ b := hw₁.continuousAt (hZc.isOpen_compl.mem_nhds hb)
        have h2 : 0 < ‖w₁ b‖ := norm_pos_iff.2 fun h ↦ hb ((h0 b).1 h)
        have h3 : ∀ᶠ y in 𝓝 b, ‖w₁ b - w₁ y‖ < 1 / 2 * ‖w₁ y‖ :=
          ((continuousAt_const.sub h1).norm).eventually_lt (continuousAt_const.mul h1.norm)
            (by simpa using h2)
        exact ⟨_, h3, fun _ ↦ w₁ b, contMDiffOn_const, fun y hy ↦ by
          rw [mem_closedBall_iff_norm]
          exact le_of_lt hy⟩)
  have hw' : ∀ b, 1 / 2 * ‖w₁ b‖ ≤ ‖w b‖ := fun b ↦ by
    have h1 := mem_closedBall_iff_norm'.1 (hw b)
    have h2 := norm_sub_norm_le (w₁ b) (w b)
    linarith
  have hwz : ∀ b, w b = 0 ↔ b ∈ Z := fun b ↦ by
    constructor
    · intro h
      have h1 := hw' b
      rw [h, norm_zero] at h1
      exact (h0 b).1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
    · intro h
      have h1 := hw b
      rw [(h0 b).2 h] at h1
      simpa using h1
  refine ⟨w, w.contMDiff, hwz, fun b hb ↦ ?_⟩
  obtain ⟨⟨y₀, v₀⟩, rfl⟩ := hZΦ hb
  obtain rfl : v₀ = 0 := (hZ _).1 hb
  let e := trivializationAt ℂ E y₀
  have hy₀ : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  let j : ℂ → B := fun u ↦ Φ (e.toOpenPartialHomeomorph.symm (y₀, u))
  have hjs : ContMDiff 𝓘(ℝ, ℂ) IB ∞ j := by
    refine hΦs.comp (contMDiffOn_univ.1 ?_)
    exact (e.contMDiffOn_symm (IB := IN)).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun u _ ↦ e.mem_target.2 hy₀
  have hj : ∀ u, j u = Φ ⟨y₀, e.symm y₀ u⟩ := fun u ↦ by
    simp only [j]
    rw [← e.mk_symm hy₀]
  have hsymm0 : e.symm y₀ (0 : ℂ) = 0 := by
    have h1 : L y₀ (e.symm y₀ (0 : ℂ)) = 0 := (hA y₀ 0).symm.trans (map_zero _)
    exact (L y₀).map_eq_zero_iff.1 h1
  have hj0 : j 0 = Φ ⟨y₀, 0⟩ := by rw [hj, hsymm0]
  -- The map along a fibre has an injective differential.
  have hψ : ContDiff ℝ ∞ (w ∘ j) := (w.contMDiff.comp hjs).contDiff
  have hD := (hψ.differentiable (by simp) 0).hasFDerivAt
  let C := ‖((A y₀).symm : ℂ →L[ℝ] ℂ)‖ + 1
  have hC : 0 < C := by positivity
  have hAC : ∀ u, ‖u‖ ≤ C * ‖A y₀ u‖ := fun u ↦ by
    have h1 := ((A y₀).symm : ℂ →L[ℝ] ℂ).le_opNorm (A y₀ u)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1
    nlinarith [norm_nonneg (A y₀ u)]
  have hinj : Injective (fderiv ℝ (w ∘ j) 0) := by
    refine injective_of_le_norm hD ?_ (c := 1 / (2 * C)) (by positivity) ?_
    · rw [Function.comp_apply, hj0]
      exact (hwz _).2 hb
    · have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖A y₀ u‖ < 1 / 2 := by
        have h2 : Continuous fun u ↦ ‖A y₀ u‖ := (A y₀).continuous.norm
        exact (h2.tendsto 0).eventually_lt_const (by simp)
      filter_upwards [h1] with u hu
      have h3 : ‖e.symm y₀ u‖ = ‖A y₀ u‖ := by rw [hA, LinearIsometryEquiv.norm_map]
      have h4 := hw' (j u)
      rw [hj, hlin _ (by rw [h3]; exact hu.le), ← hj] at h4
      have h5 : ‖L y₀ (e.symm y₀ u)‖ = ‖A y₀ u‖ := rfl
      change 1 / 2 * ‖L y₀ (e.symm y₀ u)‖ ≤ _ at h4
      rw [h5] at h4
      refine le_trans ?_ h4
      have h6 := hAC u
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
  have hsurj : Surjective (fderiv ℝ (w ∘ j) 0) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ (w ∘ j) 0 : ℂ →ₗ[ℝ] ℂ))).1 hinj
  have hcomp := hasMFDerivAt_unique hD.hasMFDerivAt (HasMFDerivAt.comp (0 : ℂ)
    (w.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    (hjs.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt)
  intro c
  obtain ⟨u, hu⟩ := hsurj c
  replace hu := (congrArg (fun D : ℂ →L[ℝ] ℂ ↦ D u) hcomp).symm.trans hu
  have hgoal : ∃ v, mfderiv IB 𝓘(ℝ, ℂ) w (j 0) v = c := ⟨_, hu⟩
  rw [hj0] at hgoal
  exact hgoal

/-- **Smooth functions with regular zeros and a given phase.** Let `Φ : E → B` be a tube of `Σ`,
with inverse `Ψ` and compact base, and let `f : B - Σ → S¹` have degree `±1` on the unit circles of
the fibres of the euclidean plane bundle `E`. There is a smooth map `B → ℂ` with zero set `Σ` and
with differential onto at the points of `Σ`. -/
theorem exists_normalFunction [IsContinuousRiemannianBundle ℂ E] [CompactSpace N]
    [FirstCountableTopology N] {Φ : TotalSpace ℂ E → B} {Ψ : B → TotalSpace ℂ E}
    (hΦ : IsOpenEmbedding Φ) (hΦs : ContMDiff (IN.prod 𝓘(ℝ, ℂ)) IB ∞ Φ)
    (hΨ : ContMDiffOn IB (IN.prod 𝓘(ℝ, ℂ)) ∞ Ψ (range Φ)) (hΨΦ : ∀ v, Ψ (Φ v) = v)
    {Z : Set B} (hZc : IsClosed Z) (hZ : ∀ v, Φ v ∈ Z ↔ v.2 = 0) (hZΦ : Z ⊆ range Φ)
    {f : B → Circle} (hf : ContinuousOn f Zᶜ) (hfΦ : ContinuousOn (f ∘ Φ) {v | v.2 ≠ 0})
    (hdeg : ∀ y, ∃ a : ℂ ≃ₗᵢ[ℝ] E y, IsUnit (fibreLoop hfΦ a).circleDegree) :
    ∃ w : B → ℂ, ContMDiff IB 𝓘(ℝ, ℂ) ∞ w ∧ (∀ b, w b = 0 ↔ b ∈ Z) ∧
      ∀ b ∈ Z, Surjective (mfderiv IB 𝓘(ℝ, ℂ) w b) := by
  classical
  obtain ⟨L, w₀, hL, hw₀, hw₀n, hw₀L, hw₀f⟩ := exists_linear_phase hfΦ hdeg
  let w₁ : B → ℂ := fun b ↦ if b ∈ range Φ then w₀ (Ψ b) else f b
  have hw₁Φ : ∀ v, w₁ (Φ v) = w₀ v := fun v ↦ by
    simp only [w₁]
    rw [ite_eq_left (mem_range_self v), hΨΦ]
  have hK : IsClosed (Φ '' {v | ‖v.2‖ ≤ 1}) :=
    ((TauCeti.isCompact_setOf_norm_le_bundle (r := fun _ : N ↦ (1 : ℝ)) continuous_const).image
      hΦ.continuous).isClosed
  refine exists_smooth_of_linear_phase hΦ hΦs hΨ hΨΦ hZc hZ hZΦ hL (w₁ := w₁) (fun b hb ↦ ?_)
    (fun b ↦ ?_) fun v hv ↦ (hw₁Φ v).trans (hw₀L v hv)
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hbΦ : b ∈ range Φ
    · have h1 : ContinuousAt (w₀ ∘ Ψ) b := (hw₀.comp_continuousOn hΨ.continuousOn).continuousAt
        (hΦ.isOpen_range.mem_nhds hbΦ)
      refine h1.congr ?_
      filter_upwards [hΦ.isOpen_range.mem_nhds hbΦ] with b' hb'
      simp only [w₁]
      rw [ite_eq_left hb', Function.comp_apply]
    · have h1 : ContinuousAt (fun b ↦ (f b : ℂ)) b := (continuous_subtype_val.comp_continuousOn
        hf).continuousAt (hZc.isOpen_compl.mem_nhds hb)
      refine h1.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h ↦ hbΦ (image_subset_range _ _ h)] with b' hb'
      by_cases h2 : b' ∈ range Φ
      · obtain ⟨v, rfl⟩ := h2
        rw [hw₁Φ, hw₀f v (not_le.1 fun h ↦ hb' ⟨v, h, rfl⟩).le]
        rfl
      · simp only [w₁]
        rw [ite_eq_right h2]
  · by_cases hbΦ : b ∈ range Φ
    · obtain ⟨v, rfl⟩ := hbΦ
      rw [hw₁Φ, hZ, ← norm_eq_zero, hw₀n, ← norm_eq_zero (a := v.2)]
      constructor
      · intro h
        rcases min_choice 1 ‖v.2‖ with h1 | h1
        · rw [h1] at h
          norm_num at h
        · rwa [h1] at h
      · intro h
        rw [h]
        simp
    · simp only [w₁]
      rw [ite_eq_right hbΦ]
      exact iff_of_false (Circle.coe_ne_zero _) fun h ↦ hbΦ (hZΦ h)

/-- **Smooth functions with regular zeros and a given phase**, for smooth plane bundles without a
metric: the map `f : B - Σ → S¹` has degree `±1` on the images of the unit circle under all linear
isomorphisms of `ℂ` with the fibres. -/
theorem exists_normalFunction_of_vectorBundle [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    [T2Space N] {E : N → Type*}
    [TopologicalSpace (TotalSpace ℂ E)] [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [∀ y, TopologicalSpace (E y)] [∀ y, IsTopologicalAddGroup (E y)]
    [∀ y, ContinuousConstSMul ℝ (E y)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E IN] [CompactSpace N]
    [FirstCountableTopology N] {Φ : TotalSpace ℂ E → B} {Ψ : B → TotalSpace ℂ E}
    (hΦ : IsOpenEmbedding Φ) (hΦs : ContMDiff (IN.prod 𝓘(ℝ, ℂ)) IB ∞ Φ)
    (hΨ : ContMDiffOn IB (IN.prod 𝓘(ℝ, ℂ)) ∞ Ψ (range Φ)) (hΨΦ : ∀ v, Ψ (Φ v) = v)
    {Z : Set B} (hZc : IsClosed Z) (hZ : ∀ v, Φ v ∈ Z ↔ v.2 = 0) (hZΦ : Z ⊆ range Φ)
    {f : B → Circle} (hf : ContinuousOn f Zᶜ)
    (hdeg : ∀ (y : N) (a : ℂ ≃L[ℝ] E y) (γ : C(Circle, Circle)),
      (∀ z : Circle, γ z = f (Φ ⟨y, a z⟩)) → IsUnit γ.circleDegree) :
    ∃ w : B → ℂ, ContMDiff IB 𝓘(ℝ, ℂ) ∞ w ∧ (∀ b, w b = 0 ↔ b ∈ Z) ∧
      ∀ b ∈ Z, Surjective (mfderiv IB 𝓘(ℝ, ℂ) w b) := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := IN) (n := ⊤) (F := ℂ) (E := E)
  let _ : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle ℂ E := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hfΦ : ContinuousOn (f ∘ Φ) {v | v.2 ≠ 0} :=
    hf.comp hΦ.continuous.continuousOn fun v hv ↦ fun h ↦ hv ((hZ v).1 h)
  refine exists_normalFunction hΦ hΦs hΨ hΨΦ hZc hZ hZΦ hf hfΦ fun y ↦ ?_
  obtain ⟨e, he, hy, hnorm⟩ := OrthonormalBasis.exists_orthonormal_trivialization (E := E)
    Complex.orthonormalBasisOneI y
  let a : ℂ ≃ₗᵢ[ℝ] E y :=
    LinearIsometryEquiv.symm ⟨e.linearEquivAt ℝ y hy, fun v ↦ hnorm y hy v⟩
  exact ⟨a, hdeg y a.toContinuousLinearEquiv _ fun z ↦ rfl⟩

end TopComb
