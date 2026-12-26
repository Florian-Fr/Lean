module

public import TopComb.CircleBoundaryIndex.FramedGluing

@[expose] public section

/-!
# Framings of pull-backs and unions

* `TopComb.FramedSurgery.isFraming_pullback`: the pull-back of a framing along a local
  diffeomorphism of manifolds with possibly different model spaces;
* `TopComb.FramedSurgery.exists_framing_push`: the framing of an open subset that corresponds to a
  framing of a manifold under an open embedding;
* `TopComb.FramedSurgery.exists_framing_of_union`: framings of two open submanifolds that agree on
  the intersection of two closed subsets give a framing of the union.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Bundle

open scoped ContDiff Manifold

namespace TopComb.FramedSurgery

variable {E E' H H' M M' V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
theorem bijective_mfderiv_of_isLocalDiffeomorph {e : M' → M} (he : IsLocalDiffeomorph I' I ∞ e)
    (x : M') : Bijective (mfderiv I' I e x) := by
  rw [← he.mfderivToContinuousLinearEquiv_coe (by simp) x]
  exact ContinuousLinearEquiv.bijective _

/-- **The pull-back of a framing** along a local diffeomorphism. -/
theorem isFraming_pullback {θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W} (h : IsFraming θ)
    {e : M' → M} (he : IsLocalDiffeomorph I' I ∞ e) :
    IsFraming fun x : M' ↦ θ (e x) ∘ₗ LinearMap.prodMap (mfderiv I' I e x).toLinearMap .id := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I' 1 M' := .of_le (n := ∞) (by simp)
  exact ⟨fun x ↦ (h.1 _).comp ((bijective_mfderiv_of_isLocalDiffeomorph he x).prodMap
    bijective_id), h.2.comp (((he.contMDiff.continuous_tangentMap (by simp)).comp
      continuous_fst).prodMk continuous_snd)⟩

/-- The image of a framing under a continuous family of isomorphisms. -/
theorem isFraming_family_comp {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W} (h : IsFraming θ) {L : M → W ≃ₗ[ℝ] W'}
    (hL : IsContinuousFamily L) : IsFraming fun x : M ↦ (L x).toLinearMap ∘ₗ θ x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hp : Continuous fun q : TangentBundle I M × V => q.1.proj :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type)).comp continuous_fst
  exact ⟨fun x ↦ (L x).bijective.comp (h.1 x), hL.continuous.comp (hp.prodMk h.2)⟩

/-- **The image of a framing** under an open embedding `s` that is a local diffeomorphism, as a
family over the image of `s`. -/
theorem exists_framing_push [Nonempty M'] {s : M' → M} (o : IsOpenEmbedding s)
    (d : IsLocalDiffeomorph I' I ∞ s) {θ : ∀ x : M', TangentSpace I' x × V →ₗ[ℝ] W}
    (h : IsFraming θ) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    ∃ θ' : ∀ z : M, TangentSpace I z × V →ₗ[ℝ] W, (∀ z ∈ range s, Bijective (θ' z)) ∧
      ContinuousOn (fun q : TangentBundle I M × V ↦ θ' q.1.proj (q.1.2, q.2))
        {q | q.1.proj ∈ range s} ∧
      ∀ x (ξ : TangentSpace I' x) (v : V), θ' (s x) (mfderiv I' I s x ξ, v) = θ x (ξ, v) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I' 1 M' := .of_le (n := ∞) (by simp)
  let r : M → M' := invFun s
  have hr : r ∘ s = id := invFun_comp o.injective
  have hr' : ∀ x, r (s x) = x := congrFun hr
  have dr : ∀ x, IsLocalDiffeomorphAt I I' ∞ r (s x) := fun x ↦ by
    refine IsLocalDiffeomorphAt.of_comp_right ?_ (d x)
    rw [hr]
    exact (Diffeomorph.refl I' M' ∞).isLocalDiffeomorph x
  have hrc : ContMDiffOn I I' ∞ r (range s) := by
    rintro _ ⟨x, rfl⟩
    exact (dr x).contMDiffAt.contMDiffWithinAt
  have hinv : ∀ x (ξ : TangentSpace I' x),
      (mfderiv I I' r (s x) (mfderiv I' I s x ξ) : E') = ξ := by
    intro x ξ
    have h1 := mfderiv_comp x ((dr x).mdifferentiableAt (by simp))
      ((d x).mdifferentiableAt (by simp))
    have h2 : (mfderiv I' I' (r ∘ s) x ξ : E') = ξ := by
      rw [hr, mfderiv_id]
      rfl
    rwa [h1] at h2
  let θ' : ∀ z : M, TangentSpace I z × V →ₗ[ℝ] W := fun z ↦
    θ (r z) ∘ₗ LinearMap.prodMap (mfderiv I I' r z).toLinearMap .id
  refine ⟨θ', ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have h1 : Bijective (mfderiv I I' r (s x)) := by
      rw [← (dr x).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ContinuousLinearEquiv.bijective _
    exact (h.1 _).comp (h1.prodMap bijective_id)
  · have h1 := hrc.continuousOn_tangentMapWithin (by simp) o.isOpen_range.uniqueMDiffOn
    have h2 : ContinuousOn (fun q : TangentBundle I M × V ↦
        ((tangentMapWithin I I' r (range s) q.1 : TangentBundle I' M'), q.2))
        {q | q.1.proj ∈ range s} :=
      (h1.comp continuousOn_fst fun q hq ↦ hq).prodMk continuousOn_snd
    refine (h.2.comp_continuousOn h2).congr fun q hq ↦ ?_
    obtain ⟨x, hx⟩ := hq
    have h3 := tangentMapWithin_eq_tangentMap (p := q.1) (I := I) (I' := I')
      (o.isOpen_range.uniqueMDiffWithinAt ⟨x, hx⟩) (hx ▸ (dr x).mdifferentiableAt (by simp))
    exact (congrArg (fun e : TangentBundle I' M' ↦ θ e.proj (e.2, q.2)) h3).symm
  · intro x ξ v
    have h1 : ∀ x' (ξ' : E'), x' = x → ξ' = ξ → θ x' (ξ', v) = θ x (ξ, v) := by
      rintro _ _ rfl rfl
      rfl
    exact h1 _ _ (hr' x) (hinv x ξ)

/-- **Framings of a union.** Let `Y` be the union of closed subsets `s₁(C₁)` and `s₂(C₂)` for open
embeddings `s₁ : M₁ → Y` and `s₂ : M₂ → Y` that are local diffeomorphisms. Framings of `M₁` and `M₂`
that correspond to each other at the common points of `s₁(C₁)` and `s₂(C₂)` give a framing of `Y`
that is equal to the given framings on `C₁` and `C₂`. -/
theorem exists_framing_of_union {E₁ E₂ H₁ H₂ M₁ M₂ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [Nonempty M₁] [Nonempty M₂] {s₁ : M₁ → M}
    {s₂ : M₂ → M} (o₁ : IsOpenEmbedding s₁) (o₂ : IsOpenEmbedding s₂)
    (d₁ : IsLocalDiffeomorph I₁ I ∞ s₁) (d₂ : IsLocalDiffeomorph I₂ I ∞ s₂)
    {θ₁ : ∀ x : M₁, TangentSpace I₁ x × V →ₗ[ℝ] W} {θ₂ : ∀ x : M₂, TangentSpace I₂ x × V →ₗ[ℝ] W}
    (h₁ : IsFraming θ₁) (h₂ : IsFraming θ₂) {C₁ : Set M₁} {C₂ : Set M₂}
    (hC₁ : IsClosed (s₁ '' C₁)) (hC₂ : IsClosed (s₂ '' C₂)) (hc : s₁ '' C₁ ∪ s₂ '' C₂ = univ)
    (hs : ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, s₁ x₁ = s₂ x₂ → ∀ (ξ₁ : E₁) (ξ₂ : E₂) (v : V),
      (mfderiv I₁ I s₁ x₁ ξ₁ : E) = mfderiv I₂ I s₂ x₂ ξ₂ → θ₁ x₁ (ξ₁, v) = θ₂ x₂ (ξ₂, v)) :
    ∃ θ : ∀ z : M, TangentSpace I z × V →ₗ[ℝ] W, IsFraming θ ∧
      (∀ x ∈ C₁, ∀ (ξ : E₁) (v : V), θ (s₁ x) (mfderiv I₁ I s₁ x ξ, v) = θ₁ x (ξ, v)) ∧
      ∀ x ∈ C₂, ∀ (ξ : E₂) (v : V), θ (s₂ x) (mfderiv I₂ I s₂ x ξ, v) = θ₂ x (ξ, v) := by
  classical
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨φ₁, b₁, c₁, e₁⟩ := exists_framing_push o₁ d₁ h₁
  obtain ⟨φ₂, b₂, c₂, e₂⟩ := exists_framing_push o₂ d₂ h₂
  have hag : ∀ z ∈ s₁ '' C₁, z ∈ s₂ '' C₂ → φ₁ z = φ₂ z := by
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx⟩
    refine LinearMap.ext fun ⟨ζ, v⟩ ↦ ?_
    obtain ⟨ξ₁, rfl⟩ := (bijective_mfderiv_of_isLocalDiffeomorph d₁ x₁).2 ζ
    obtain ⟨ξ₂, hξ₂⟩ := (bijective_mfderiv_of_isLocalDiffeomorph d₂ x₂).2
      (mfderiv I₁ I s₁ x₁ ξ₁ : E)
    refine (e₁ x₁ ξ₁ v).trans ((hs x₁ hx₁ x₂ hx₂ hx.symm ξ₁ ξ₂ v hξ₂.symm).trans ?_)
    refine (e₂ x₂ ξ₂ v).symm.trans ?_
    have h1 : ∀ z (ζ ζ' : E), z = s₁ x₁ → ζ = ζ' → φ₂ z (ζ, v) = φ₂ (s₁ x₁) (ζ', v) := by
      rintro _ _ _ rfl rfl
      rfl
    exact h1 _ _ _ hx hξ₂
  let θ : ∀ z : M, TangentSpace I z × V →ₗ[ℝ] W := fun z ↦ if z ∈ s₁ '' C₁ then φ₁ z else φ₂ z
  have t₁ : ∀ z ∈ s₁ '' C₁, θ z = φ₁ z := fun z hz ↦ ite_eq_left hz
  have t₂ : ∀ z ∈ s₂ '' C₂, θ z = φ₂ z := fun z hz ↦ by
    by_cases hz' : z ∈ s₁ '' C₁
    · exact (t₁ z hz').trans (hag z hz' hz)
    · exact ite_eq_right hz'
  have hcov : ∀ z, z ∈ s₁ '' C₁ ∨ z ∈ s₂ '' C₂ := fun z ↦ hc.ge (mem_univ z)
  have hp : Continuous fun q : TangentBundle I M × V => q.1.proj :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type)).comp continuous_fst
  refine ⟨θ, ⟨fun z ↦ ?_, ?_⟩, fun x hx ξ v ↦ ?_, fun x hx ξ v ↦ ?_⟩
  · rcases hcov z with hz | hz
    · rw [t₁ z hz]
      exact b₁ z (image_subset_range _ _ hz)
    · rw [t₂ z hz]
      exact b₂ z (image_subset_range _ _ hz)
  · have k₁ : ContinuousOn (fun q : TangentBundle I M × V ↦ θ q.1.proj (q.1.2, q.2))
        {q | q.1.proj ∈ s₁ '' C₁} :=
      (c₁.mono fun q hq ↦ image_subset_range _ _ hq).congr fun q hq ↦ by rw [t₁ _ hq]
    have k₂ : ContinuousOn (fun q : TangentBundle I M × V ↦ θ q.1.proj (q.1.2, q.2))
        {q | q.1.proj ∈ s₂ '' C₂} :=
      (c₂.mono fun q hq ↦ image_subset_range _ _ hq).congr fun q hq ↦ by rw [t₂ _ hq]
    refine continuousOn_univ.1 ((k₁.union_of_isClosed k₂ (hC₁.preimage hp) (hC₂.preimage hp)).mono
      fun q _ ↦ hcov _)
  · rw [t₁ _ (mem_image_of_mem _ hx)]
    exact e₁ x ξ v
  · rw [t₂ _ (mem_image_of_mem _ hx)]
    exact e₂ x ξ v

end TopComb.FramedSurgery
