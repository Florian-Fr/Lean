module

public import TopComb.TransformationGroups.SmoothKnots.BundleFrame
public import TopComb.TransformationGroups.SmoothKnots.Realization

/-!
# The normal bundle of the fixed point set of an `O(n)`-knot manifold

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Lemma VI.7.1
(p. 333). Let `M` be an `O(n)`-knot manifold, `n ≥ 2`, and let `φ : E(ξ) → M` be an invariant
tubular neighbourhood of the fixed point set `M^G`, where `ξ` is a euclidean `O(n)`-vector bundle.
Then `ξ` is a trivial `O(n)`-bundle.

* `TopComb.IsKnotManifold.exists_framePair_map`: there is an equivariant map `M → ℂⁿ` that preserves
  the isotropy groups;
* `TopComb.IsInvariantTube.exists_isFibreFrame`: the fibres of `ξ` are isometric to `ℂⁿ`;
* `TopComb.IsKnotManifold.exists_trivialization`: Lemma VI.7.1.
-/

@[expose] public section

noncomputable section

open Bundle Set Function Manifold Topology Module Filter MulAction Matrix TauCeti
  TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Maps to `ℂⁿ` -/

section Map

variable {n k : ℕ}

/-- **Equivariant maps to `ℂⁿ`.** Let `φ : M → X` be the orbit map of an `O(n)`-space over a compact
contractible manifold `X` of dimension `k + 3` with the orbit types of an `O(n)`-knot manifold over
`(X, Σ)`. There is an equivariant map `μ : M → ℂⁿ` that preserves the isotropy groups. -/
theorem exists_framePair_map_of_isOrbitMap (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ContractibleSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
    {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} (hZ : IsClosed Z) (hZo : IsOrientableManifold k Z)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
    (hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ) φ)
    (hφt : ∀ p : M, orbitTypeOf (orthogonalGroup (Fin n) ℝ) p =
      knotStructure n ((𝓡∂ (k + 2 + 1)).boundary X) (Subtype.val '' Z) (φ p)) :
    ∃ μ : M → FramePair n, Continuous μ ∧
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, μ (g • p) = g • μ p) ∧
        ∀ (g : orthogonalGroup (Fin n) ℝ) p, g • μ p = μ p ↔ g • p = p := by
  obtain ⟨c, hc, ⟨i1⟩, ⟨oB⟩⟩ := exists_boundaryData (k := k) (X := X)
  obtain ⟨i2, ⟨oA⟩⟩ := hZo
  have : SecondCountableTopology X := secondCountableTopology_of_chartedSpace k X
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  have hcl : IsClosed ((𝓡∂ (k + 2 + 1)).boundary X) :=
    (𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
  have : CompactSpace ((𝓡∂ (k + 2 + 1)).boundary X) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hpc := c.pathConnectedSpace_compl hZ oB oA
  have : ConnectedSpace ↥Zᶜ := @PathConnectedSpace.connectedSpace _ _ hpc
  obtain ⟨e, he⟩ := hφ.exists_homeomorph
  have hσ : knotStructure n (range c.bottom) (c.bottom '' Z) =
      knotStructure n ((𝓡∂ (k + 2 + 1)).boundary X) (Subtype.val '' Z) := by
    rw [hc]
    exact congrArg (fun B ↦ knotStructure n B (Subtype.val '' Z)) Subtype.range_coe
  let s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' Z)) M :=
    ⟨e, by
      rintro ⟨p⟩
      change knotStructure n _ _ (e (Quotient.mk _ p)) = _
      rw [he, hσ, ← hφt]
      rfl⟩
  obtain ⟨S, hS, ⟨θ, hθ⟩⟩ := exists_gramSpaceOver_equivalent hn c hZ s
  refine ⟨fun p ↦ Pullback.snd _ (θ p), (Pullback.snd _).continuous.comp θ.continuous,
    fun g p ↦ ?_, fun g p ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · change Pullback.snd _ (θ (g • p)) = _
    rw [θ.map_smul]
    rfl
  · refine θ.injective ?_
    exact (θ.map_smul g p).trans (Pullback.ext rfl h)
  · change g • Pullback.snd _ (θ p) = Pullback.snd _ (θ p)
    conv_rhs => rw [← h, θ.map_smul]
    rfl

/-- **Equivariant maps to `ℂⁿ`.** For an `O(n)`-knot manifold `M` there is an equivariant map
`μ : M → ℂⁿ` that preserves the isotropy groups. -/
theorem IsKnotManifold.exists_framePair_map (hn : 2 ≤ n) {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] (hM : IsKnotManifold n k M) :
    ∃ μ : M → FramePair n, Continuous μ ∧
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, μ (g • p) = g • μ p) ∧
        ∀ (g : orthogonalGroup (Fin n) ℝ) p, g • μ p = μ p ↔ g • p = p := by
  let X := orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M
  have : T2Space X := t2Space_orbitRel_quotient
  have : ContractibleSpace X := hM.contractible
  let _ : ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X := hM.isManifoldWithBoundary.chartedSpace
  have hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ) (Quotient.mk _ : M → X) := isOrbitMap_quotientMk
  have hB : (𝓡∂ (k + 2 + 1)).boundary X = manifoldBoundary X (k + 2) :=
    (manifoldBoundary_eq_boundary (X := X)).symm
  let Z : Set ((𝓡∂ (k + 2 + 1)).boundary X) :=
    Subtype.val ⁻¹' (Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M)
  have hZ : Subtype.val '' Z =
      (Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M : Set X) := by
    rw [Subtype.image_preimage_coe, inter_eq_right, hB]
    exact hM.fixedPoints_subset
  have hfcl : IsClosed (fixedPoints (orthogonalGroup (Fin n) ℝ) M) := by
    have h1 : fixedPoints (orthogonalGroup (Fin n) ℝ) M =
        ⋂ g : orthogonalGroup (Fin n) ℝ, {p | g • p = p} := by
      ext p
      simp
    rw [h1]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id
  have : CompactSpace (fixedPoints (orthogonalGroup (Fin n) ℝ) M) :=
    isCompact_iff_compactSpace.1 hfcl.isCompact
  have hmem : ∀ p : fixedPoints (orthogonalGroup (Fin n) ℝ) M,
      (Quotient.mk _ p.1 : X) ∈ (𝓡∂ (k + 2 + 1)).boundary X := fun p ↦ by
    rw [hB]
    exact hM.fixedPoints_subset ⟨p, p.2, rfl⟩
  let f : fixedPoints (orthogonalGroup (Fin n) ℝ) M → Z :=
    fun p ↦ ⟨⟨Quotient.mk _ p.1, hmem p⟩, p, p.2, rfl⟩
  have hfb : Bijective f := by
    refine ⟨fun p p' h ↦ ?_, ?_⟩
    · have h1 : (Quotient.mk _ p.1 : X) = Quotient.mk _ p'.1 :=
        congrArg (fun z : Z ↦ (z.1.1 : X)) h
      obtain ⟨g, hg⟩ := (hφ.eq_iff _ _).1 h1
      exact Subtype.ext (hg.symm.trans (p'.2 g))
    · rintro ⟨⟨q, hq⟩, p, hp, hpq⟩
      exact ⟨⟨p, hp⟩, Subtype.ext (Subtype.ext hpq)⟩
  have hfc : Continuous f :=
    ((hφ.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  let e : fixedPoints (orthogonalGroup (Fin n) ℝ) M ≃ₜ Z :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  have hZcl : IsClosed Z :=
    ((hfcl.isCompact.image hφ.continuous).isClosed).preimage continuous_subtype_val
  refine exists_framePair_map_of_isOrbitMap (X := X) hn hZcl (hM.orientable.of_homeomorph e.symm)
    hφ fun p ↦ ?_
  rw [hM.orbitTypeOf_eq, hZ, hB]

end Map

/-! ### Independent pairs -/

/-- A pair of vectors whose isotropy group lies in that of `(e₀, e₁)` is independent. -/
theorem notMem_dependentPairs_of_stabilizer {n : ℕ} (hn : 2 ≤ n) {M : FramePair n}
    (h : ∀ g : orthogonalGroup (Fin n) ℝ, g • M = M → g • basePair hn = basePair hn) :
    M ∉ dependentPairs n := fun h0 ↦ by
  have h1 : ‖(pairGram M).2‖ = (pairGram M).1 := by
    have h2 : (gramTheta M).1 = 0 := h0
    rw [gramTheta_fst, Complex.normSq_eq_norm_sq, sub_eq_zero] at h2
    exact ((pow_left_inj₀ (pairGram_fst_nonneg M) (norm_nonneg _) two_ne_zero).1 h2).symm
  obtain ⟨g, hg⟩ := (norm_pairGram_eq_iff hn M).1 h1
  have h3 := (norm_pairGram_eq_iff hn (basePair hn)).2 ⟨g, fun a ha ↦ by
    have h4 := h (g⁻¹ * a * g) (by rw [mul_smul, mul_smul, hg a ha, inv_smul_smul])
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h4
    exact h4⟩
  rw [pairGram_basePair, norm_zero] at h3
  norm_num at h3

/-! ### The fibres of the tube -/

section Tube

variable {n k : ℕ} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  [MulAction (orthogonalGroup (Fin n) ℝ) A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : A → Type} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ (𝓡 k)]
  [MulAction (orthogonalGroup (Fin n) ℝ) (TotalSpace F ξ)]
  {f : A → M} {φ : TotalSpace F ξ → M}

omit [MulAction (orthogonalGroup (Fin n) ℝ) A] [∀ x, Module ℝ (ξ x)] [VectorBundle ℝ F ξ]
  [ContMDiffVectorBundle ∞ F ξ (𝓡 k)] in
/-- The rank of the normal bundle of the fixed point set is `2 n`. -/
theorem IsInvariantTube.finrank_eq [Nonempty A]
    (hφ : IsInvariantTube (orthogonalGroup (Fin n) ℝ) (𝓡 k) (𝓡 (2 * n + k)) f φ) :
    finrank ℝ F = 2 * n := by
  let x := Classical.arbitrary A
  let e := (hφ.isLocalDiffeomorph ⟨x, 0⟩).mfderivToContinuousLinearEquiv (by simp)
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin k) × F) =
      finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + k))) := LinearEquiv.finrank_eq e.toLinearEquiv
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
  omega

omit [ContMDiffVectorBundle ∞ F ξ (𝓡 k)] in
/-- **The fibres of the normal bundle of the fixed point set.** Suppose that there is an equivariant
map `μ : M → ℂⁿ` that preserves the isotropy groups. Then the fibres of a tube `φ : E(ξ) → M` of
the fixed point set are isometric to the representation `ℂⁿ`. -/
theorem IsInvariantTube.exists_isFibreFrame (hn : 2 ≤ n)
    (hφ : IsInvariantTube (orthogonalGroup (Fin n) ℝ) (𝓡 k) (𝓡 (2 * n + k)) f φ)
    (hf : range f = fixedPoints (orthogonalGroup (Fin n) ℝ) M)
    (h : IsSmoothGVectorBundle I (𝓡 k) (orthogonalGroup (Fin n) ℝ) F ξ)
    (hA : ∀ (g : orthogonalGroup (Fin n) ℝ) (x : A), g • x = x)
    {γ : ContMDiffRiemannianMetric (𝓡 k) ∞ F ξ}
    (hγ : IsInvariantMetric (orthogonalGroup (Fin n) ℝ) γ) {μ : M → FramePair n}
    (hμ : ∀ (g : orthogonalGroup (Fin n) ℝ) p, g • μ p = μ p ↔ g • p = p) (x : A) :
    ∃ P : FramePair n ≃ₗ[ℝ] ξ x, IsFibreFrame h hA γ x P := by
  have : Nonempty A := ⟨x⟩
  have := isTopologicalAddGroup_fiber F ξ
  have := continuousSMul_fiber F ξ
  let _ : RiemannianBundle ξ := ⟨γ.toRiemannianMetric⟩
  have hin : ∀ v w : ξ x, inner ℝ v w = γ.inner x v w := fun _ _ ↦ rfl
  let e := (VectorBundle.continuousLinearEquivAt ℝ F ξ x).toLinearEquiv
  have : FiniteDimensional ℝ (ξ x) := e.symm.finiteDimensional
  have hinj : ∀ v w : ξ x, (⟨x, v⟩ : TotalSpace F ξ) = ⟨x, w⟩ → v = w := fun v w hvw ↦ by
    simpa using hvw
  let ρ : orthogonalGroup (Fin n) ℝ →* (ξ x →L[ℝ] ξ x) :=
    { toFun := fun g ↦ LinearMap.toContinuousLinearMap (h.fibreRep hA x g)
      map_one' := by
        ext v
        change h.fibreRep hA x 1 v = v
        rw [map_one]
        rfl
      map_mul' := fun g g' ↦ by
        ext v
        change h.fibreRep hA x (g * g') v = h.fibreRep hA x g (h.fibreRep hA x g' v)
        rw [map_mul]
        rfl }
  have hρ : ∀ g v, ρ g v = h.fibreRep hA x g v := fun _ _ ↦ rfl
  -- the isotropy groups
  have hstab : ∀ g v, ρ g v = v ↔ g • φ ⟨x, v⟩ = φ ⟨x, v⟩ := fun g v ↦ by
    rw [← hφ.map_smul, hφ.injective.eq_iff, h.smul_mk_fibreRep hA, hρ]
    exact ⟨fun h1 ↦ by rw [h1], hinj _ _⟩
  have hV : IsPairRep ρ := fun v ↦ ⟨μ (φ ⟨x, v⟩), fun g ↦ (hstab g v).trans (hμ g _).symm⟩
  have hcont : ∀ v, Continuous fun g ↦ ρ g v := fun v ↦ by
    refine (FiberBundle.totalSpaceMk_isInducing F ξ x).continuous_iff.2 ?_
    have h1 : Continuous fun g : orthogonalGroup (Fin n) ℝ ↦ g • (⟨x, v⟩ : TotalSpace F ξ) :=
      h.contMDiff_smul.continuous.comp (continuous_id.prodMk continuous_const)
    exact h1.congr fun g ↦ h.smul_mk_fibreRep hA g x v
  have hfix : ∀ v, (∀ g, ρ g v = v) → v = 0 := fun v hv ↦ by
    have h1 : φ ⟨x, v⟩ ∈ range f := by
      rw [hf]
      exact fun g ↦ (hstab g v).1 (hv g)
    obtain ⟨y, hy⟩ := h1
    rw [← hφ.map_zero, hφ.injective.eq_iff] at hy
    obtain rfl : y = x := congrArg TotalSpace.proj hy
    exact (hinj _ _ hy).symm
  obtain ⟨P, hP, hPi⟩ := hV.exists_isometry hn hcont
    (fun g v w ↦ inner_fibreRep hγ g x v w) (e.finrank_eq.trans hφ.finrank_eq) hfix
  exact ⟨P, hP, hPi⟩

/-- **Lemma VI.7.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 333). Let `M` be
an `O(n)`-knot manifold, `n ≥ 2`, and `φ : E(ξ) → M` an invariant tubular neighbourhood of the fixed
point set `M^G`: `ξ` is a smooth `O(n)`-vector bundle with an invariant inner product over a
manifold `A`, and `φ` is an equivariant open embedding that on the zero section is a smooth
embedding `f : A → M` with image `M^G`. Then `ξ` is a trivial `O(n)`-bundle: there is an
equivariant diffeomorphism `Θ : E(ξ) → A × ℂⁿ` over `A` that is a linear isometry on every
fibre. -/
theorem IsKnotManifold.exists_trivialization [FiniteDimensional ℝ EG]
    [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)] [IsManifold (𝓡 k) ∞ A] [T2Space A]
    [SigmaCompactSpace A] [T2Space M] [CompactSpace M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] (hM : IsKnotManifold n k M) (hn : 2 ≤ n)
    (hf : range f = fixedPoints (orthogonalGroup (Fin n) ℝ) M)
    (h : IsSmoothGVectorBundle I (𝓡 k) (orthogonalGroup (Fin n) ℝ) F ξ)
    {γ : ContMDiffRiemannianMetric (𝓡 k) ∞ F ξ}
    (hγ : IsInvariantMetric (orthogonalGroup (Fin n) ℝ) γ)
    (hφ : IsInvariantTube (orthogonalGroup (Fin n) ℝ) (𝓡 k) (𝓡 (2 * n + k)) f φ) :
    ∃ Θ : TotalSpace F ξ ≃ₘ⟮(𝓡 k).prod 𝓘(ℝ, F), (𝓡 k).prod 𝓘(ℝ, FramePair n)⟯
        (A × FramePair n),
      (∀ p, (Θ p).1 = p.proj) ∧ (∀ x, IsLinearMap ℝ fun v : ξ x ↦ (Θ ⟨x, v⟩).2) ∧
        (∀ (g : orthogonalGroup (Fin n) ℝ) p, (Θ (g • p)).2 = g • (Θ p).2) ∧
          ∀ x v w, pairInner (Θ ⟨x, v⟩).2 (Θ ⟨x, w⟩).2 = γ.inner x v w := by
  have hA : ∀ (g : orthogonalGroup (Fin n) ℝ) (x : A), g • x = x := fun g x ↦ by
    have h1 : f x ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M := hf ▸ mem_range_self x
    have h2 : φ (g • ⟨x, 0⟩) = φ ⟨x, 0⟩ := by rw [hφ.map_smul, hφ.map_zero, h1 g]
    exact (h.proj_smul g ⟨x, 0⟩).symm.trans (congrArg TotalSpace.proj (hφ.injective h2))
  have : Nonempty A := by
    obtain ⟨p, hp⟩ := hM.connected.nonempty
    rw [← hf] at hp
    exact ⟨hp.choose⟩
  obtain ⟨μ, hμc, hμg, hμ⟩ := hM.exists_framePair_map hn
  refine exists_equivariant_metric_equiv (h := h) (hA := hA) hγ hn (m := fun p ↦ μ (φ p))
    (hμc.comp hφ.isLocalDiffeomorph.contMDiff.continuous)
    (fun g p ↦ by rw [hφ.map_smul, hμg]) fun x ↦ ?_
  obtain ⟨P, hP⟩ := hφ.exists_isFibreFrame hn hf h hA hγ hμ x
  refine ⟨P, hP, notMem_dependentPairs_of_stabilizer hn fun g hg ↦ P.injective ?_⟩
  rw [hμ, ← hφ.map_smul, hφ.injective.eq_iff, h.smul_mk_fibreRep hA, ← hP.map_smul] at hg
  simpa using hg

end Tube

end TopComb
