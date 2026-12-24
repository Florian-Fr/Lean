module

public import TopComb.TransformationGroups.SmoothTubes.AmbientIsotopy
public import TopComb.TransformationGroups.SmoothTubes.Uniqueness
public import TopComb.TransformationGroups.SmoothKnots.FixedPointTube
public import TopComb.TransformationGroups.SmoothActions.Strata

/-!
# Two tubes of the fixed point set of a knot manifold

Let `τ, τ' : ℂⁿ × N → M` be tubes of the fixed point set of the `O(n)`-knot manifold `M` with the
same restriction to `0 × N`. By the uniqueness of invariant tubular neighbourhoods there is an
equivariant diffeomorphism `D` of `M` such that `D⁻¹ τ` and `τ'` differ near `0 × N` by equivariant
isometries `z ↦ a(y) z + b(y) z̄` of the fibres `ℂⁿ` (compare G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, p. 334: the structure group of the normal bundle is
`O(2)`). These isometries induce on the orbit space `ℝ₊ × ℂ` of `ℂⁿ` orthogonal maps of `ℂ`.

* `TopComb.planeTurn a b`: the map `(p₀, w) ↦ (p₀, ā² w + b² w̄)`;
* `TopComb.IsKnotManifold.exists_diffeomorph_tube`: the comparison of the two tubes.
-/

@[expose] public section

noncomputable section

open Bundle Set Function Matrix MulAction Manifold Topology TauCeti

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

/-! ### Isometries of the fibres and the orbit space -/

section Turn

variable {n : ℕ}

/-- The map of `ℝ × ℂ` induced by `z ↦ a z + b z̄`, if `|a|² + |b|² = 1` and `a b = 0`. -/
def planeTurn (a b : ℂ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, conj a ^ 2 * p.2 + b ^ 2 * conj p.2)

theorem normSq_of_isometry {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1)
    (hab : a * b = 0) : (a * conj a = 1 ∧ b = 0) ∨ (a = 0 ∧ b * conj b = 1) := by
  rcases mul_eq_zero.1 hab with h0 | h0
  · rw [h0, map_zero, zero_add] at h
    exact .inr ⟨h0, by rw [Complex.mul_conj, h, Complex.ofReal_one]⟩
  · rw [h0, map_zero, add_zero] at h
    exact .inl ⟨by rw [Complex.mul_conj, h, Complex.ofReal_one], h0⟩

theorem planeTurn_planeTurn {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1)
    (hab : a * b = 0) (p : ℝ × ℂ) : planeTurn (conj a) b (planeTurn a b p) = p := by
  refine Prod.ext rfl ?_
  simp only [planeTurn, map_add, map_mul, map_pow, Complex.conj_conj]
  rcases normSq_of_isometry h hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    linear_combination (a * conj a + 1) * p.2 * h1
  · rw [h1]
    simp only [map_zero]
    linear_combination (b * conj b + 1) * p.2 * h2

theorem normSq_planeTurn {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1)
    (hab : a * b = 0) (p : ℝ × ℂ) : ‖(planeTurn a b p).2‖ = ‖p.2‖ := by
  rcases normSq_of_isometry h hab with ⟨-, h2⟩ | ⟨h1, -⟩
  · have h3 : ‖a‖ ^ 2 = 1 := by simpa [h2, Complex.normSq_eq_norm_sq] using h
    simp [planeTurn, h2, h3]
  · have h3 : ‖b‖ ^ 2 = 1 := by simpa [h1, Complex.normSq_eq_norm_sq] using h
    simp [planeTurn, h1, h3]

theorem norm_planeTurn {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1)
    (hab : a * b = 0) (p : ℝ × ℂ) : ‖planeTurn a b p‖ = ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def, normSq_planeTurn h hab]
  rfl

/-- **The map of the orbit space induced by an equivariant isometry.** -/
theorem gramTheta_frameRight_of_isometry {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1)
    (hab : a * b = 0) (z : FramePair n) :
    gramTheta (frameRight a b z) = planeTurn a b (gramTheta z) := by
  have hab' : conj a * b = 0 := by
    rcases mul_eq_zero.1 hab with h | h <;> simp [h]
  have h1 : pairGram (frameRight a b z) = planeTurn a b (pairGram z) := by
    rw [pairGram_frameRight, h, mul_assoc _ a b, hab]
    refine Prod.ext (by simp [planeTurn]) ?_
    change _ = conj a ^ 2 * (pairGram z).2 + b ^ 2 * conj (pairGram z).2
    linear_combination 2 * ((pairGram z).1 : ℂ) * hab'
  have h2 := normSq_planeTurn h hab (pairGram z)
  refine Prod.ext ?_ ?_
  · change (gramTheta _).1 = (gramTheta z).1
    rw [gramTheta_fst, gramTheta_fst, h1, Complex.normSq_eq_norm_sq, h2,
      Complex.normSq_eq_norm_sq]
    rfl
  · rw [gramTheta_snd, h1]
    change _ = conj a ^ 2 * (gramTheta z).2 + b ^ 2 * conj (gramTheta z).2
    rw [gramTheta_snd]
    rfl

theorem contDiff_planeCoeff (hn : 2 ≤ n) : ContDiff ℝ ∞ (planeCoeff hn) := by
  have h : ∀ {f g : FramePair n → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun M ↦ (⟨f M, g M⟩ : ℂ) := fun hf hg ↦
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have h0 : ContDiff ℝ ∞ fun M : FramePair n ↦ inner ℝ (sigmaE0 hn) M.1 :=
    contDiff_const.inner ℝ contDiff_fst
  have h1 : ContDiff ℝ ∞ fun M : FramePair n ↦ inner ℝ (sigmaE1 hn) M.1 :=
    contDiff_const.inner ℝ contDiff_fst
  have h2 : ContDiff ℝ ∞ fun M : FramePair n ↦ inner ℝ (sigmaE0 hn) M.2 :=
    contDiff_const.inner ℝ contDiff_snd
  have h3 : ContDiff ℝ ∞ fun M : FramePair n ↦ inner ℝ (sigmaE1 hn) M.2 :=
    contDiff_const.inner ℝ contDiff_snd
  exact (h ((h0.add h3).div_const 2) ((h1.sub h2).div_const 2)).prodMk
    (h ((h0.sub h3).div_const 2) ((h1.add h2).div_const 2))

end Turn

/-! ### The comparison -/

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

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 (2 * n + k)) ∞ M] [CompactSpace N] [T2Space N]
  [IsManifold (𝓡 k) ∞ N] in
/-- **Trivial tubes are invariant tubes** of every bundle with a trivialization. -/
theorem isInvariantTube_of_trivialization [MulAction (orthogonalGroup (Fin n) ℝ) N]
    (hN : ∀ (g : orthogonalGroup (Fin n) ℝ) (y : N), g • y = y)
    (hτ : IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ)
    (hτi : Injective τ)
    (hτg : ∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ (g • v, y) = g • τ (v, y)) {f : N → M}
    (hτ0 : ∀ y, τ (0, y) = f y)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ξ : N → Type*}
    [TopologicalSpace (TotalSpace F ξ)] [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)]
    [∀ x, Module ℝ (ξ x)] [FiberBundle F ξ] [MulAction (orthogonalGroup (Fin n) ℝ) (TotalSpace F ξ)]
    (hξ : ∀ (g : orthogonalGroup (Fin n) ℝ) (p : TotalSpace F ξ), (g • p).proj = g • p.proj)
    (Θ : TotalSpace F ξ ≃ₘ⟮(𝓡 k).prod 𝓘(ℝ, F), (𝓡 k).prod 𝓘(ℝ, FramePair n)⟯ (N × FramePair n))
    (hΘ₁ : ∀ p, (Θ p).1 = p.proj) (hΘ₂ : ∀ x, IsLinearMap ℝ fun v : ξ x ↦ (Θ ⟨x, v⟩).2)
    (hΘ₃ : ∀ (g : orthogonalGroup (Fin n) ℝ) p, (Θ (g • p)).2 = g • (Θ p).2) :
    IsInvariantTube (orthogonalGroup (Fin n) ℝ) (𝓡 k) (𝓡 (2 * n + k)) f
      fun p : TotalSpace F ξ ↦ τ (Θ p).swap := by
  have hsw : IsLocalDiffeomorph ((𝓡 k).prod 𝓘(ℝ, FramePair n)) (𝓘(ℝ, FramePair n).prod (𝓡 k)) ∞
      (Prod.swap : N × FramePair n → _) :=
    (Diffeomorph.prodComm (𝓡 k) 𝓘(ℝ, FramePair n) N (FramePair n) ∞).isLocalDiffeomorph
  refine ⟨fun q ↦ ?_, fun q q' h ↦ ?_, fun g p ↦ ?_, fun y ↦ ?_⟩
  · exact IsLocalDiffeomorphAt.comp (hg := hτ _)
      (hf := IsLocalDiffeomorphAt.comp (hg := hsw _) (hf := Θ.isLocalDiffeomorph q))
  · exact Θ.injective (Prod.swap_injective (hτi h))
  · refine Eq.trans (congrArg τ ?_) (hτg g (Θ p).2 (Θ p).1)
    refine Prod.ext (hΘ₃ g p) ?_
    change (Θ (g • p)).1 = (Θ p).1
    rw [hΘ₁, hξ, hN, hΘ₁]
  · rw [← hτ0]
    exact congrArg τ (Prod.ext (hΘ₂ y).map_zero (hΘ₁ _))

include I in
/-- **Comparison of two tubes of the fixed point set** (compare Bredon, *Introduction to Compact
Transformation Groups*, p. 334, and Theorem VI.2.6 (p. 310)). Let `τ` and `τ'` be equivariant
diffeomorphisms of `ℂⁿ × N` onto neighbourhoods of the fixed point set of the `O(n)`-knot manifold
`M` that agree on `0 × N`. There are an equivariant diffeomorphism `D` of `M` and smooth functions
`a, b : N → ℂ` with `|a|² + |b|² = 1`, `a b = 0` and `D(τ'(a(y) z + b(y) z̄, y)) = τ(z, y)` for
`‖θ(z)‖ ≤ 1`. -/
theorem IsKnotManifold.exists_diffeomorph_tube (hM : IsKnotManifold n k M) (hn : 2 ≤ n)
    (hτ : IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ)
    (hτi : Injective τ)
    (hτg : ∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ (g • v, y) = g • τ (v, y))
    (hτ' : IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ')
    (hτi' : Injective τ')
    (hτg' : ∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ' (g • v, y) = g • τ' (v, y))
    (h0 : ∀ y, τ' (0, y) = τ (0, y))
    (hr : range (fun y ↦ τ (0, y)) = fixedPoints (orthogonalGroup (Fin n) ℝ) M) :
    ∃ (D : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M) (a b : N → ℂ),
      (∀ (g : orthogonalGroup (Fin n) ℝ) x, D (g • x) = g • D x) ∧
      ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ a ∧ ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ b ∧
      (∀ y, Complex.normSq (a y) + Complex.normSq (b y) = 1) ∧ (∀ y, a y * b y = 0) ∧
      ∀ z y, ‖gramTheta z‖ ≤ 1 → D (τ' (frameRight (a y) (b y) z, y)) = τ (z, y) := by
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
  obtain ⟨D, hD, hDK⟩ := H.exists_diffeomorph I hK (by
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
