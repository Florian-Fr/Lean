module

public import TopComb.TransformationGroups.SmoothKnots.TubeComparison

/-!
# Equivariant isotopies between tubes of the fixed point set

The equivariant diffeomorphisms of `TopComb.TubeIsotopic.exists_diffeomorph` and
`TopComb.IsKnotManifold.exists_diffeomorph_tube` are the ends of equivariant isotopies of `M` that
start at the identity (compare G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Theorem VI.3.1 (p. 313)). The isotopies are needed to decide whether the
induced diffeomorphism of the orbit space preserves the orientation. The proofs are those of the two
theorems.

* `TopComb.TubeIsotopic.exists_diffeotopy`: isotopic invariant tubes;
* `TopComb.IsKnotManifold.exists_diffeotopy_tube`: two tubes of the fixed point set of an
  `O(n)`-knot manifold.
-/

@[expose] public section

noncomputable section

open Bundle Set Function Matrix MulAction Manifold Topology TauCeti

open scoped ContDiff Manifold

namespace TopComb

section Tubes

variable {G : Type*} [Group G]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G] [CompactSpace G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IA]
  [MulAction G (TotalSpace F ξ)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {η : A → Type*} [TopologicalSpace (TotalSpace F' η)]
  [∀ x, TopologicalSpace (η x)] [∀ x, AddCommGroup (η x)] [∀ x, Module ℝ (η x)]
  [FiberBundle F' η] {f : A → M} {φ : TotalSpace F ξ → M} {ψ : TotalSpace F' η → M}
  {θ : SmoothBundleEquiv IA F ξ F' η}

include I in
/-- **Isotopic tubes are carried to each other by equivariant isotopies** (compare Bredon,
*Introduction to Compact Transformation Groups*, Theorems VI.2.6 (p. 310) and VI.3.1 (p. 313)). In
addition to `TopComb.TubeIsotopic.exists_diffeomorph`, the diffeomorphism is the end of an
equivariant isotopy of `M`. -/
theorem TubeIsotopic.exists_diffeotopy (H : TubeIsotopic G IA IM f φ ψ θ)
    {C : Set (TotalSpace F ξ)} (hC : IsCompact C) (hCg : ∀ (g : G), ∀ p ∈ C, g • p ∈ C) :
    ∃ D : Diffeotopy IM ∞ M, (∀ (t : unitInterval) (g : G) x, D (t, g • x) = g • D (t, x)) ∧
      ∀ p ∈ C, D.final (ψ (θ.total p)) = φ p := by
  obtain ⟨Φ, hΦ, hΦt, hΦ0, hΦ1⟩ := H
  have hs : ∀ t : ℝ, ContMDiff (IA.prod 𝓘(ℝ, F)) IM ∞ fun p : TotalSpace F ξ ↦ Φ (t, p) :=
    fun t ↦ hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  let S : SmoothIsotopy (I := IA.prod 𝓘(ℝ, F)) (J := IM) (n := ∞) ⟨_, hs 0⟩ ⟨_, hs 1⟩ :=
    { toContMDiffMap := ⟨fun q : unitInterval × TotalSpace F ξ ↦ Φ (q.1, q.2),
        hΦ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)⟩
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl
      isSmoothEmbedding := fun t ↦
        ⟨(hΦt t).isLocalDiffeomorph.isImmersion_of_boundaryless,
          (IsOpenEmbedding.of_continuous_injective_isOpenMap (hs t).continuous
            (hΦt t).injective (hΦt t).isLocalDiffeomorph.isOpenMap).isEmbedding⟩ }
  obtain ⟨Λ, -, -, -, hΛ⟩ := S.exists_diffeotopy_apply_eq hC (m := ⊤) le_top (by simp)
  let s : ℝ → unitInterval := fun t ↦ projIcc 0 1 zero_le_one (tubeStep t)
  have hst : ∀ t, (s t : ℝ) = tubeStep t := fun t ↦
    congrArg Subtype.val (projIcc_of_mem _ ⟨tubeStep_nonneg t, tubeStep_le_one t⟩)
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod IM) ((𝓡∂ 1).prod IM) ∞ fun q : ℝ × M ↦ (s q.1, q.2) :=
    ((contMDiffOn_projIcc.comp_contMDiff contDiff_tubeStep.contMDiff
      fun t ↦ ⟨tubeStep_nonneg t, tubeStep_le_one t⟩).comp contMDiff_fst).prodMk contMDiff_snd
  have hs0 : s 0 = 0 := Subtype.ext ((hst 0).trans (tubeStep_of_le (by norm_num)))
  have hs1 : s 1 = 1 := Subtype.ext ((hst 1).trans (tubeStep_of_ge (by norm_num)))
  obtain ⟨Ψ, hΨ, hΨe, -⟩ := exists_equivariant_diffeotopy_of_real (J := I) (G := G)
    (F := fun q : ℝ × M ↦ Λ (s q.1, q.2)) (Finv := fun q ↦ Λ.symm (s q.1, q.2))
    (Λ.contMDiff.comp hsm) (Λ.symm.contMDiff.comp hsm)
    (fun q ↦ by
      rw [Diffeotopy.symm_apply, Diffeotopy.coe_apply]
      exact Λ.symm_apply_apply (_, _))
    (fun q ↦ by
      rw [Diffeotopy.symm_apply, Diffeotopy.coe_apply]
      exact Λ.apply_symm_apply (_, _))
    (fun x ↦ by rw [hs0, Λ.apply_zero]) isCompact_univ (fun x hx ↦ (hx (mem_univ x)).elim)
  have hΛ' : ∀ t : unitInterval, ∀ p ∈ C, Λ (t, Φ (0, p)) = Φ (Real.smoothTransition t, p) :=
    fun t p hp ↦ hΛ t p hp
  refine ⟨Ψ, hΨ, fun p hp ↦ ?_⟩
  · rw [Diffeotopy.final_apply, ← hΦ0 0 p (by norm_num), hΨe _ fun t g ↦ ?_]
    · change Λ (s 1, _) = _
      rw [hs1, hΛ' _ p hp, hΦ1 _ p]
      simp
      norm_num
    · change Λ (s t, g • Φ (0, p)) = g • Λ (s t, Φ (0, p))
      rw [← (hΦt 0).map_smul, hΛ' _ _ (hCg g p hp), hΛ' _ p hp, (hΦt _).map_smul]

end Tubes

section Compare

variable {n k : ℕ}
  {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]
  {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
  {τ τ' : FramePair n × N → M}

include I in
/-- **Comparison of two tubes of the fixed point set by an isotopy** (compare Bredon, *Introduction
to Compact Transformation Groups*, p. 334, and Theorem VI.2.6 (p. 310)). In addition to
`TopComb.IsKnotManifold.exists_diffeomorph_tube`, the diffeomorphism is the end of an equivariant
isotopy of `M`. -/
theorem IsKnotManifold.exists_diffeotopy_tube (hM : IsKnotManifold n k M) (hn : 2 ≤ n)
    (hτ : IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ)
    (hτi : Injective τ)
    (hτg : ∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ (g • v, y) = g • τ (v, y))
    (hτ' : IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ')
    (hτi' : Injective τ')
    (hτg' : ∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ' (g • v, y) = g • τ' (v, y))
    (h0 : ∀ y, τ' (0, y) = τ (0, y))
    (hr : range (fun y ↦ τ (0, y)) = fixedPoints (orthogonalGroup (Fin n) ℝ) M) :
    ∃ (D : Diffeotopy (𝓡 (2 * n + k)) ∞ M) (a b : N → ℂ),
      (∀ (t : unitInterval) (g : orthogonalGroup (Fin n) ℝ) x, D (t, g • x) = g • D (t, x)) ∧
      ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ a ∧ ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ b ∧
      (∀ y, Complex.normSq (a y) + Complex.normSq (b y) = 1) ∧ (∀ y, a y * b y = 0) ∧
      ∀ z y, ‖gramTheta z‖ ≤ 1 → D.final (τ' (frameRight (a y) (b y) z, y)) = τ (z, y) := by
  have : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M :=
    ContMDiffSMul.continuousSMul (I := I) (I' := 𝓡 (2 * n + k)) ∞
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * n + k))) M
  have hcl : IsClosed (fixedPoints (orthogonalGroup (Fin n) ℝ) M) :=
    isClosed_fixedPoints_of_contMDiffSMul I (𝓡 (2 * n + k))
  -- The embedding of `N`.
  have hj : ContMDiff (𝓡 k) (𝓘(ℝ, FramePair n).prod (𝓡 k)) ∞ fun y : N ↦ ((0 : FramePair n), y) :=
    contMDiff_const.prodMk contMDiff_id
  have hf : ContMDiff (𝓡 k) (𝓡 (2 * n + k)) ∞ fun y ↦ τ (0, y) := hτ.contMDiff.comp hj
  have hfi : Injective fun y ↦ τ (0, y) := fun y y' h ↦ congrArg Prod.snd (hτi h)
  have hemb : IsSmoothEmbedding (𝓡 k) (𝓡 (2 * n + k)) ∞ fun y ↦ τ (0, y) := by
    refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun y ↦ ?_,
      (hf.continuous.isClosedEmbedding hfi).isEmbedding⟩
    refine hf.contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id
      (g := fun x ↦ ((hτ (0, y)).localInverse x).2) isOpen_univ (mem_univ y) (by simp) ?_ ?_
    · exact ((contMDiff_snd _).comp _ (hτ (0, y)).contMDiffAt_localInverse).mdifferentiableAt
        (by simp)
    · filter_upwards [hj.continuous.continuousAt.eventually
        (hτ (0, y)).localInverse_eventuallyEq_left] with y' hy'
      exact congrArg Prod.snd hy'
  let f : SmoothEmbedding (𝓡 k) (𝓡 (2 * n + k)) ∞ N M := .ofIsSmoothEmbedding _ hemb
  have hfv : ⇑f = fun y ↦ τ (0, y) := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
  let _ : MulAction (orthogonalGroup (Fin n) ℝ) N :=
    { smul := fun _ y ↦ y, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have hN : ∀ (g : orthogonalGroup (Fin n) ℝ) (y : N), g • y = y := fun _ _ ↦ rfl
  have : ContMDiffSMul I (𝓡 k) ∞ (orthogonalGroup (Fin n) ℝ) N := ⟨contMDiff_snd⟩
  have hrange : range f = fixedPoints (orthogonalGroup (Fin n) ℝ) M := by rw [hfv, hr]
  have hfg : ∀ (g : orthogonalGroup (Fin n) ℝ) (y : N), f (g • y) = g • f y := fun g y ↦ by
    rw [hN]
    exact ((hrange ▸ mem_range_self y : f y ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M) g).symm
  have hfcl : IsClosed (range f) := by rw [hrange]; exact hcl
  -- The normal bundle and its trivialization.
  obtain ⟨ξ, φ, hφ, -⟩ := exists_isInvariantTube I f hfg hfcl isOpen_univ (subset_univ _)
  obtain ⟨γ, hγ⟩ := ξ.isGBundle.exists_isInvariantMetric
  obtain ⟨Θ, hΘ₁, hΘ₂, hΘ₃, hΘ₄⟩ := hM.exists_trivialization hn hrange ξ.isGBundle hγ hφ
  have hT := isInvariantTube_of_trivialization hN hτ hτi hτg (fun y ↦ (congrFun hfv y).symm)
    ξ.isGBundle.proj_smul Θ hΘ₁ hΘ₂ hΘ₃
  have hT' := isInvariantTube_of_trivialization hN hτ' hτi' hτg'
    (fun y ↦ (h0 y).trans (congrFun hfv y).symm) ξ.isGBundle.proj_smul Θ hΘ₁ hΘ₂ hΘ₃
  obtain ⟨θ₀, H₀⟩ := hT.exists_tubeIsotopic I f hfg hfcl ξ.isGBundle ξ.isGBundle hT'
  obtain ⟨θ, hθ, H⟩ := H₀.exists_isMetricEquiv ξ.isGBundle hT' hγ hγ
  have hθg : ∀ (g : orthogonalGroup (Fin n) ℝ) p, θ.total (g • p) = g • θ.total p :=
    H.equivariant hT'
  -- The equivalence `θ` in the coordinates of `Θ`.
  have hlin : ∀ y, ∃ C : FramePair n →ₗ[ℝ] FramePair n,
      (∀ z, Θ (θ.total (Θ.symm (y, z))) = (y, C z)) ∧
      ∀ z, (pairGram (C z)).1 = (pairGram z).1 := by
    intro y
    let A : ξ.Fiber y →ₗ[ℝ] FramePair n := (hΘ₂ y).mk' _
    have hA : ∀ v, Θ ⟨y, v⟩ = (y, A v) := fun v ↦ Prod.ext (hΘ₁ _) rfl
    have hAb : Bijective A := by
      refine ⟨fun v w h ↦ ?_, fun z ↦ ?_⟩
      · have h1 : Θ ⟨y, v⟩ = Θ ⟨y, w⟩ := by rw [hA, hA, h]
        exact eq_of_heq (TotalSpace.mk.inj (Θ.injective h1)).2
      · obtain ⟨⟨y', v⟩, hv⟩ := Θ.surjective (y, z)
        obtain rfl : y' = y := (hΘ₁ _).symm.trans (congrArg Prod.fst hv)
        exact ⟨v, congrArg Prod.snd hv⟩
    let E := LinearEquiv.ofBijective A hAb
    have hE : ∀ z, Θ.symm (y, z) = ⟨y, E.symm z⟩ := fun z ↦ by
      refine Θ.injective ?_
      change Θ _ = Θ _
      rw [Diffeomorph.apply_symm_apply, hA]
      exact Prod.ext rfl (E.apply_symm_apply z).symm
    refine ⟨A ∘ₗ (θ.toEquiv y).toLinearMap ∘ₗ E.symm.toLinearMap, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [hE]
      exact hA _
    · rw [← pairInner_self, ← pairInner_self]
      refine (hΘ₄ y _ _).trans ((hθ y _ _).trans ((hΘ₄ y _ _).symm.trans ?_))
      exact congrArg₂ pairInner (E.apply_symm_apply z) (E.apply_symm_apply z)
  choose C hC hCi using hlin
  have hsg : ∀ (g : orthogonalGroup (Fin n) ℝ) y z, Θ.symm (y, g • z) = g • Θ.symm (y, z) := by
    intro g y z
    refine Θ.injective ?_
    change Θ _ = Θ _
    rw [Diffeomorph.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · rw [hΘ₁, ξ.isGBundle.proj_smul, hN, ← hΘ₁, Diffeomorph.apply_symm_apply]
    · rw [hΘ₃, Diffeomorph.apply_symm_apply]
  have hCg : ∀ y (g : orthogonalGroup (Fin n) ℝ) z, C y (g • z) = g • C y z := by
    intro y g z
    have h2 := congrArg Prod.snd (hC y (g • z))
    rw [hsg, hθg, hΘ₃, hC] at h2
    exact h2.symm
  have hCs : ContMDiff (𝓡 k) 𝓘(ℝ, FramePair n) ∞ fun y ↦ C y (basePair hn) := by
    have h1 : ContMDiff (𝓡 k) 𝓘(ℝ, FramePair n) ∞
        fun y ↦ (Θ (θ.total (Θ.symm (y, basePair hn)))).2 :=
      contMDiff_snd.comp (Θ.contMDiff.comp (θ.total.contMDiff.comp (Θ.symm.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const))))
    exact h1.congr fun y ↦ by rw [hC]
  have hab := fun y ↦ planeCoeff_of_isometry hn (hCg y) (hCi y)
  let K : Set ξ.Total := Θ.symm '' (univ ×ˢ (gramTheta ⁻¹' Metric.closedBall 0 1))
  have hK : IsCompact K := (isCompact_univ.prod
    ((KnotModel.isProperMap_gramTheta (n := n)).isCompact_preimage
      (isCompact_closedBall _ _))).image Θ.symm.contMDiff.continuous
  obtain ⟨D, hD, hDK⟩ := H.exists_diffeotopy I hK (by
    rintro g _ ⟨⟨y, z⟩, ⟨-, hz⟩, rfl⟩
    refine ⟨(y, g • z), ⟨mem_univ y, ?_⟩, hsg g y z⟩
    rw [mem_preimage, gramTheta_smul]
    exact hz)
  refine ⟨D, fun y ↦ (planeCoeff hn (C y (basePair hn))).1,
    fun y ↦ (planeCoeff hn (C y (basePair hn))).2, hD,
    (contDiff_fst.comp (contDiff_planeCoeff hn)).contMDiff.comp hCs,
    (contDiff_snd.comp (contDiff_planeCoeff hn)).contMDiff.comp hCs,
    fun y ↦ (hab y).1, fun y ↦ (hab y).2, fun z y hz ↦ ?_⟩
  have h1 := hDK (Θ.symm (y, z)) ⟨(y, z), ⟨mem_univ y, mem_closedBall_zero_iff.2 hz⟩, rfl⟩
  beta_reduce at h1
  rw [hC, Diffeomorph.apply_symm_apply] at h1
  rw [← eq_frameRight_of_equivariant hn (hCg y)]
  exact h1

end Compare

end TopComb
