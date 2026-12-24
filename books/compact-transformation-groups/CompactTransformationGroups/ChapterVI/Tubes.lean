module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.SmoothActions.NormalStrata
public import TopComb.TransformationGroups.SmoothNormalBundles.OrbitNormalBundle
public import TopComb.TransformationGroups.SmoothTubes.Uniqueness
public import TopComb.TransformationGroups.StrataDimension
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Smooth actions: orbits, orbit bundles and invariant tubular neighborhoods

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Sections VI.1 and VI.2: Theorem VI.1.2 (p. 302), Corollary VI.1.3 (p. 303), Theorem VI.2.1
(p. 304), Theorem VI.2.2 (p. 306), Corollary VI.2.5 (p. 309) and Theorem VI.2.6 (p. 310).

Encodings. A Lie group is a group with a smooth structure `LieGroup I ∞ G` modelled without
boundary on a finite-dimensional real space, and a smooth action on a smooth manifold `M`
(Hausdorff with a countable base, without boundary) is `ContMDiffSMul I IM ∞ G M`. The quotient
`G ⧸ K` by a closed subgroup `K` has the smooth structure `Subgroup.quotientChartedSpaceOfIsClosed`
for which `G → G ⧸ K` is a submersion.

A smooth `G`-vector bundle `ξ` over the `G`-manifold `A` is a smooth real vector bundle with a
smooth action of `G` on the total space `E(ξ)` for which `g` maps the fibre over `x` linearly into
the fibre over `g x` (`TopComb.IsSmoothGVectorBundle`; `TopComb.SmoothGVectorBundle` as one object).

A closed invariant submanifold of `M` is given by an equivariant smooth embedding `f : A → M` of a
`G`-manifold with closed image. An open invariant tubular neighborhood is a smooth `G`-vector bundle
`ξ` over `A` with an equivariant diffeomorphism `φ` of `E(ξ)` onto an open subset of `M` that is `f`
on the zero section (`TopComb.IsInvariantTube`). A closed one is the restriction of such a map to
the unit disc bundle `D(ξ)` of an invariant inner product (`TopComb.IsClosedInvariantTube`).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology MulAction TopComb Manifold Module

open scoped ContDiff Manifold

namespace CompactTransformationGroups

/-! ### Theorem VI.1.2 and Corollary VI.1.3 -/

section Orbits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **Theorem VI.1.2** (p. 302). If `G × M → M` is a smooth action of a Lie group `G` and `x ∈ M`,
the canonical map `α_x : G/G_x → M`, `g G_x ↦ g x`, is an injective immersion of smooth manifolds.
For an arbitrary Lie group this is the sense of the word embedding in the statement; for compact `G`
see `theorem_VI_1_2_isEmbedding`. -/
theorem theorem_VI_1_2 (x : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I
      (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
    IsImmersion 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM ∞
        (ofQuotientStabilizer G x) ∧
      Function.Injective (ofQuotientStabilizer G x) :=
  ⟨isImmersion_ofQuotientStabilizer I IM x, injective_ofQuotientStabilizer G x⟩

/-- **Theorem VI.1.2** (p. 302), compact groups. If the Lie group `G` is compact, the canonical map
`α_x : G/G_x → M` is an immersion and a homeomorphism onto its image, that is, a smooth
embedding. -/
theorem theorem_VI_1_2_isEmbedding [CompactSpace G] (x : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I
      (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
    IsSmoothEmbedding 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM ∞
      (ofQuotientStabilizer G x) :=
  isSmoothEmbedding_ofQuotientStabilizer I IM x

/-- The canonical map `α_x : G/G_x → G(x)`, `g G_x ↦ g x`, onto the orbit. -/
def orbitCanonicalMap (G : Type*) [Group G] {M : Type*} [MulAction G M] (x : M) :
    G ⧸ stabilizer G x → orbit G x :=
  (orbitEquivQuotientStabilizer G x).symm

/-- **Corollary VI.1.3** (p. 303). If a compact Lie group `G` acts smoothly on `M`, then each orbit
`G(x)` is a submanifold of `M`, and `α_x : G/G_x → G(x)` is a diffeomorphism.

In detail: near each of its points the subset `G(x)` is a linear subspace in a smooth chart of `M`;
it has a smooth structure for which the inclusion `G(x) → M` is a smooth embedding; and for every
such structure the map `α_x` is a diffeomorphism. -/
theorem corollary_VI_1_3 [CompactSpace G] [SecondCountableTopology M] (x : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I
      (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
    letI Q := Subgroup.QuotientModelSpace I (stabilizer G x)
    IsSmoothSubmanifold IM (orbit G x) ∧
      (∃ _ : ChartedSpace Q (orbit G x), IsManifold 𝓘(ℝ, Q) ∞ (orbit G x) ∧
        IsSmoothEmbedding 𝓘(ℝ, Q) IM ∞ (Subtype.val : orbit G x → M)) ∧
      ∀ {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
        (J : ModelWithCorners ℝ E' H') [ChartedSpace H' (orbit G x)],
        IsSmoothEmbedding J IM ∞ (Subtype.val : orbit G x → M) →
          ∃ D : (G ⧸ stabilizer G x) ≃ₘ⟮𝓘(ℝ, Q), J⟯ orbit G x, ⇑D = orbitCanonicalMap G x := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
  have := Subgroup.isManifold_quotientOfIsClosed (I := I)
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have h := isSmoothEmbedding_ofQuotientStabilizer I IM (G := G) x
  have hval : ∀ q : G ⧸ stabilizer G x,
      (orbitCanonicalMap G x q : M) = ofQuotientStabilizer G x q := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H g => rfl
  have hcomp : (Subtype.val : orbit G x → M) ∘ orbitCanonicalMap G x = ofQuotientStabilizer G x :=
    funext hval
  refine ⟨isSmoothSubmanifold_orbit I IM x, ?_, fun {E'} _ _ {H'} _ J _ hJ ↦ ?_⟩
  · let e : orbit G x ≃ₜ G ⧸ stabilizer G x :=
      (Equiv.toHomeomorphOfIsInducing (orbitEquivQuotientStabilizer G x).symm
        (IsInducing.of_comp_iff IsInducing.subtypeVal |>.1 (hcomp ▸ h.isEmbedding.isInducing))).symm
    let _ : ChartedSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) (orbit G x) :=
      e.pullbackChartedSpace
    have hman := e.pullback_isManifold
      𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) ∞
    let D := e.pullbackDiffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) ∞
    refine ⟨_, hman, ?_⟩
    have h1 : (Subtype.val : orbit G x → M) = ofQuotientStabilizer G x ∘ D := funext fun y ↦ by
      rw [Homeomorph.coe_pullbackDiffeomorph]
      change (y : M) = ofQuotientStabilizer G x (orbitEquivQuotientStabilizer G x y)
      rw [← hval]
      exact congrArg Subtype.val ((orbitEquivQuotientStabilizer G x).symm_apply_apply y).symm
    rw [h1]
    exact TauCeti.isSmoothEmbedding_comp_isLocalDiffeomorph D.isLocalDiffeomorph
      D.toHomeomorph.isEmbedding h
  · let e := (orbitEquivQuotientStabilizer G x).symm
    have h1 : ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) J ∞
        (orbitCanonicalMap G x) := hJ.contMDiff_iff_comp.2 (hcomp ▸ h.contMDiff)
    have h2 : ContMDiff J 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) ∞ e.symm := by
      refine h.contMDiff_iff_comp.2 (hJ.contMDiff.congr fun y ↦ ?_)
      change ofQuotientStabilizer G x (e.symm y) = y
      rw [← hval]
      exact congrArg Subtype.val (e.apply_symm_apply y)
    exact ⟨⟨e, h1, h2⟩, rfl⟩

end Orbits

/-! ### Theorem VI.2.1 -/

section InnerProducts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IM]
  [MulAction G (TotalSpace F ξ)]

/-- **Theorem VI.2.1** (p. 304). Let `G` be a compact Lie group and let `ξ` be a smooth `G`-vector
bundle on the manifold `M`, which is Hausdorff and `σ`-compact. Then there is a smooth inner product
`⟨·, ·⟩` on `ξ` that is invariant: `⟨g v, g w⟩ = ⟨v, w⟩` for all `g ∈ G` and all `v`, `w` in a fibre
of `ξ`. -/
theorem theorem_VI_2_1 (h : IsSmoothGVectorBundle I IM G F ξ) :
    ∃ γ : ContMDiffRiemannianMetric IM ∞ F ξ, IsInvariantMetric G γ :=
  h.exists_isInvariantMetric

end InnerProducts

/-! ### Theorems VI.2.2 and VI.2.6 -/

section Tubes

universe u w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type u} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  [MulAction G A] [ContMDiffSMul I IA ∞ G A]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  (f : TauCeti.SmoothEmbedding IA IM ∞ A M) (hf : ∀ (g : G) (x : A), f (g • x) = g • f x)
  (hclosed : IsClosed (range f))

include hf hclosed

/-- **Theorem VI.2.2** (p. 306). Let the compact Lie group `G` act smoothly on `M` and let `A ⊆ M`
be a closed invariant submanifold, the image of the equivariant smooth embedding `f`. Then `A` has
an open invariant tubular neighborhood in `M`: a smooth `G`-vector bundle `ξ` on `A` and an
equivariant diffeomorphism `φ` of `E(ξ)` onto an open neighborhood of `A` whose restriction to the
zero section is the inclusion of `A`. -/
theorem theorem_VI_2_2 :
    ∃ (ξ : SmoothGVectorBundle.{u, 0, w} I IA G A) (φ : ξ.Total → M),
      IsInvariantTube G IA IM f φ := by
  obtain ⟨ξ, φ, hφ, -⟩ := exists_isInvariantTube I f hf hclosed isOpen_univ (subset_univ _)
  exact ⟨ξ, φ, hφ⟩

/-- **Theorem VI.2.2** (p. 306), closed tubular neighborhoods. Let the compact Lie group `G` act
smoothly on `M` and let `A ⊆ M` be a closed invariant submanifold, the image of the equivariant
smooth embedding `f`. Then `A` has a closed invariant tubular neighborhood in `M`: a smooth
`G`-vector bundle `ξ` on `A` with an invariant inner product `γ`, and a map `D(ξ) → M` that is the
restriction to the unit disc bundle of an open invariant tubular neighborhood. -/
theorem theorem_VI_2_2_closed :
    ∃ (ξ : SmoothGVectorBundle.{u, 0, w} I IA G A)
      (γ : ContMDiffRiemannianMetric IA ∞ ξ.Model ξ.Fiber) (φ : unitDisc γ → M),
      IsClosedInvariantTube G IA IM f γ φ := by
  obtain ⟨ξ, γ, φ, hφ, -⟩ :=
    exists_isClosedInvariantTube I f hf hclosed isOpen_univ (subset_univ _)
  exact ⟨ξ, γ, φ, hφ⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IA]
  [MulAction G (TotalSpace F ξ)] (hξ : IsSmoothGVectorBundle I IA G F ξ)
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {η : A → Type*} [TopologicalSpace (TotalSpace F' η)]
  [∀ x, TopologicalSpace (η x)] [∀ x, AddCommGroup (η x)] [∀ x, Module ℝ (η x)]
  [FiberBundle F' η] [VectorBundle ℝ F' η] [ContMDiffVectorBundle ∞ F' η IA]
  [MulAction G (TotalSpace F' η)] (hη : IsSmoothGVectorBundle I IA G F' η)

include hξ hη

/-- **Theorem VI.2.6** (p. 310), open tubular neighborhoods. Let the compact Lie group `G` act
smoothly on `M` and let `A ⊆ M` be a closed invariant submanifold, the image of the equivariant
smooth embedding `f`. Any two open invariant tubular neighborhoods `φ : E(ξ) → M` and
`ψ : E(η) → M` of `A` are equivariantly isotopic: there are an equivalence `θ : E(ξ) → E(η)` of
smooth vector bundles, which is equivariant, and a map `Φ : [0, 1] × E(ξ) → M`, `Φ(t, v) = φ_t(v)`,
that is smooth, such that each `φ_t` is an open invariant tubular neighborhood, `φ_1 = φ` and
`φ_0 = ψ ∘ θ`. Moreover `φ_t` is constant for `t` near `0` and for `t` near `1`. -/
theorem theorem_VI_2_6 {φ : TotalSpace F ξ → M} {ψ : TotalSpace F' η → M}
    (hφ : IsInvariantTube G IA IM f φ) (hψ : IsInvariantTube G IA IM f ψ) :
    ∃ (θ : SmoothBundleEquiv IA F ξ F' η) (Φ : unitInterval × TotalSpace F ξ → M),
      (∀ (g : G) (p : TotalSpace F ξ), θ.total (g • p) = g • θ.total p) ∧
        ContMDiff ((𝓡∂ 1).prod (IA.prod 𝓘(ℝ, F))) IM ∞ Φ ∧
        (∀ t, IsInvariantTube G IA IM f fun p ↦ Φ (t, p)) ∧
        (∀ p, Φ (1, p) = φ p) ∧ (∀ p, Φ (0, p) = ψ (θ.total p)) ∧
        ∀ (t : unitInterval) (p : TotalSpace F ξ), (2 / 3 ≤ (t : ℝ) → Φ (t, p) = φ p) ∧
          ((t : ℝ) ≤ 1 / 3 → Φ (t, p) = ψ (θ.total p)) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : CompleteSpace F' := FiniteDimensional.completeSpace ℝ F'
  obtain ⟨θ, H⟩ := hφ.exists_tubeIsotopic I f hf hclosed hξ hη hψ
  have hθ := H.equivariant hψ
  obtain ⟨Φ, h1, h2, h3, h4⟩ := H
  refine ⟨θ, fun z ↦ Φ (z.1, z.2), hθ, h1.comp ((contMDiff_subtypeVal_Icc.comp
    contMDiff_fst).prodMk contMDiff_snd), fun t ↦ h2 t, fun p ↦ h4 _ p (by norm_num),
    fun p ↦ h3 _ p (by norm_num), fun t p ↦ ⟨h4 t p, h3 t p⟩⟩

/-- **Theorem VI.2.6** (p. 310), closed tubular neighborhoods. Let the compact Lie group `G` act
smoothly on `M` and let `A ⊆ M` be a closed invariant submanifold, the image of the equivariant
smooth embedding `f`. Any two closed invariant tubular neighborhoods `φ : D(ξ) → M` and
`ψ : D(η) → M` of `A` are equivariantly isotopic: there are an equivalence `θ : E(ξ) → E(η)` of
smooth vector bundles, which is equivariant and preserves the inner products, and a smooth map
`Φ : [0, 1] × E(ξ) → M`, `Φ(t, v) = φ_t(v)`, such that each `φ_t` is an open invariant tubular
neighborhood, so that its restriction to `D(ξ)` is a closed one, and on `D(ξ)` one has `φ_1 = φ` and
`φ_0 = ψ ∘ θ`. Moreover the restriction of `φ_t` to `D(ξ)` is constant for `t` near `0` and for `t`
near `1`. -/
theorem theorem_VI_2_6_closed {γ : ContMDiffRiemannianMetric IA ∞ F ξ}
    {γ' : ContMDiffRiemannianMetric IA ∞ F' η} {φ : unitDisc γ → M} {ψ : unitDisc γ' → M}
    (hφ : IsClosedInvariantTube G IA IM f γ φ) (hψ : IsClosedInvariantTube G IA IM f γ' ψ) :
    ∃ (θ : SmoothBundleEquiv IA F ξ F' η) (hθ : θ.IsMetricEquiv γ γ')
      (Φ : unitInterval × TotalSpace F ξ → M),
      (∀ (g : G) (p : TotalSpace F ξ), θ.total (g • p) = g • θ.total p) ∧
        ContMDiff ((𝓡∂ 1).prod (IA.prod 𝓘(ℝ, F))) IM ∞ Φ ∧
        (∀ t, IsInvariantTube G IA IM f fun p ↦ Φ (t, p)) ∧
        (∀ p : unitDisc γ, Φ (1, p) = φ p) ∧
        (∀ p : unitDisc γ, Φ (0, p) = ψ ⟨θ.total p, hθ.total_mem_unitDisc p⟩) ∧
        ∀ (t : unitInterval) (p : unitDisc γ), (2 / 3 ≤ (t : ℝ) → Φ (t, p) = φ p) ∧
          ((t : ℝ) ≤ 1 / 3 → Φ (t, p) = ψ ⟨θ.total p, hθ.total_mem_unitDisc p⟩) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : CompleteSpace F' := FiniteDimensional.completeSpace ℝ F'
  obtain ⟨θ, hg, hθ, Φ, h1, h2, h3, h4⟩ :=
    exists_closedTubeIsotopic I f hf hclosed hξ hη hφ hψ
  refine ⟨θ, hθ, fun z ↦ Φ (z.1, z.2), hg, h1.comp ((contMDiff_subtypeVal_Icc.comp
    contMDiff_fst).prodMk contMDiff_snd), fun t ↦ h2 t, fun p ↦ h4 _ p (by norm_num),
    fun p ↦ h3 _ p (by norm_num), fun t p ↦ ⟨h4 t p, h3 t p⟩⟩

end Tubes

/-! ### Corollary VI.2.5 -/

section OrbitBundles

universe w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I in
/-- **Corollary VI.2.5** (p. 309). Let the compact Lie group `G` act smoothly on `M`. The set
`M_(H)` of the points on orbits of type `G/H` is a locally closed smooth submanifold of `M`, whose
components may have different dimensions. See `corollary_VI_2_5_bundle` for the bundle
`M_(H) → M_(H)/G` with fibre `G/H`. -/
theorem corollary_VI_2_5 (H : Subgroup G) :
    IsLocallyClosed (pointsOfType G H : Set M) ∧
      IsSmoothSubmanifold IM (pointsOfType G H : Set M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  exact ⟨isLocallyClosed_pointsOfType (isFiniteDimRealLieGroup_of_lieGroup I G) H,
    isSmoothSubmanifold_pointsOfType I IM H⟩

variable {H : Subgroup G} (hH : IsClosed (H : Set G)) (V : Type*) [AddCommGroup V] [Module ℝ V]
  [DistribMulAction H V]

omit hH in
/-- **Corollary VI.2.5** (p. 309), the parts of `M_(H)`. For a representation `V` of `H` let
`M_α ⊆ M` be the invariant set of the points `x` for which the pair of `G_x` and its representation
`V_x` on the part of `T_x M` normal to the orbit and without fixed vectors is conjugate to `(H, V)`.
Then `M_α` is an open and closed subset of `M_(H)`, and every point of `M_(H)` belongs to `M_α` for
a representation `V` of `H`. -/
theorem corollary_VI_2_5_parts :
    ((normalStratum I IM H V : SubMulAction G M) : Set M) ⊆ pointsOfType G H ∧
      IsClopen {y : (pointsOfType G H : Set M) |
        (y : M) ∈ (normalStratum I IM H V : SubMulAction G M)} ∧
      ∀ x ∈ (pointsOfType G H : Set M), ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℝ W)
        (_ : DistribMulAction H W), x ∈ (normalStratum I IM H W : SubMulAction G M) := by
  refine ⟨fun _ ↦ mem_pointsOfType_of_mem_normalStratum, isClopen_normalStratum H V, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (show OrbitType.mk (stabilizer G x) = _ from hx)
  have h : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ stabilizer G x := fun g ↦ by
    rw [← ha, Subgroup.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      simpa [mul_assoc] using hk
    · exact fun hg ↦ ⟨_, hg, by simp [mul_assoc]⟩
  let c : H →* stabilizer G x :=
    { toFun := fun k ↦ ⟨a⁻¹ * k * a, (h k).1 k.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun k l ↦ Subtype.ext (by simp [mul_assoc]) }
  let act : DistribMulAction H (NormalRepresentation I IM G x) := DistribMulAction.compHom _ c
  exact ⟨NormalRepresentation I IM G x, inferInstance, inferInstance, act,
    a, h, LinearEquiv.refl ℝ (NormalRepresentation I IM G x), fun k v ↦ rfl⟩

/-- **Corollary VI.2.5** (p. 309), the bundle. Let `M_α` be one of the open and closed parts of
`M_(H)`, see `corollary_VI_2_5_parts`, and let `B_α ⊆ M/G` be its orbit space. The spaces `M_α` and
`B_α` are smooth manifolds, with an embedding `M_α → M`, and `M_α → B_α` is a smooth bundle with
fibre `G/H`.

In detail: `M_α` has a smooth structure for which the inclusion `M_α → M` is a smooth embedding and
`G` acts smoothly; `B_α` has a smooth structure for which `π : M_α → B_α` is smooth; both spaces are
Hausdorff with a countable base; and every point of `B_α` has an open neighborhood `W` with an
equivariant diffeomorphism `Φ : π⁻¹(W) → W × G/H` over `W`. -/
theorem corollary_VI_2_5_bundle :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := normalStratumChartedSpace I IM M hH V
    letI := normalStratumOrbitChartedSpace I IM M hH V
    letI J := 𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      𝓘(ℝ, StratumModelSpace (EM := EM) I H V)
    letI Mα : SubMulAction G M := normalStratum I IM H V
    IsManifold J ∞ Mα ∧ IsSmoothEmbedding J IM ∞ (Subtype.val : Mα → M) ∧
      ContMDiffSMul I J ∞ G Mα ∧ T2Space Mα ∧ SecondCountableTopology Mα ∧
      IsManifold 𝓘(ℝ, StratumModelSpace (EM := EM) I H V) ∞ (orbitImage Mα) ∧
      T2Space (orbitImage Mα) ∧ SecondCountableTopology (orbitImage Mα) ∧
      ∃ hπ : ContMDiff J 𝓘(ℝ, StratumModelSpace (EM := EM) I H V) ∞ (orbitProjection Mα),
        ∀ b : orbitImage Mα, ∃ (W : TopologicalSpace.Opens (orbitImage Mα)) (_ : b ∈ W)
          (Φ : W.comap ⟨orbitProjection Mα, hπ.continuous⟩ ≃ₘ^∞⟮J,
            𝓘(ℝ, StratumModelSpace (EM := EM) I H V).prod
              𝓘(ℝ, Subgroup.QuotientModelSpace I H)⟯ (W × (G ⧸ H))),
          (∀ y, ((Φ y).1 : orbitImage Mα) = orbitProjection Mα y) ∧
            ∀ (g : G) (y y' : W.comap ⟨orbitProjection Mα, hπ.continuous⟩),
              (y' : Mα) = g • (y : Mα) → (Φ y').2 = g • (Φ y).2 := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hH
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : ProperSMul G M := TauCeti.properSMul_of_compactSpace G M
  have : T2Space (orbitRel.Quotient G M) := t2Space_quotient_mulAction_of_properSMul
  have : SecondCountableTopology (orbitRel.Quotient G M) :=
    ContinuousConstSMul.secondCountableTopology (Γ := G) (T := M)
  have h := isOrbitAtlas_normalStratum I IM M hH V
  have hq := isOrbitProjection_normalStratum I IM M (G := G) (H := H) V
  exact ⟨h.isManifold_total, isSmoothEmbedding_subtype_val_of_orbitCharts I hH IM _
      (exists_isOrbitChart_normalStratum hH finrank_euclideanSpace_fin),
    h.contMDiffSMul_total, IsEmbedding.subtypeVal.t2Space,
    IsEmbedding.subtypeVal.secondCountableTopology, h.isManifold_base hq _,
    IsEmbedding.subtypeVal.t2Space, IsEmbedding.subtypeVal.secondCountableTopology,
    h.contMDiff_proj hq _, h.exists_trivialization hq _⟩

end OrbitBundles

end CompactTransformationGroups
