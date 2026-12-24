module

public import TopComb.TransformationGroups.SmoothKnots.Realization

/-!
# Knot manifolds over a pair are topologically equivalent

Let `(X, Σ)` be a pair with `Σ` connected and `dim X ≥ 4`, and let `M` and `M'` be `O(n)`-knot
manifolds over `(X, Σ)`. By Theorem V.10.2 of G. E. Bredon, *Introduction to Compact Transformation
Groups*, Academic Press, 1972 (p. 285), there is one equivalence class over `X` of locally smooth
`O(n)`-spaces with these orbit types.

* `TopComb.IsKnotPair.exists_gramFamily`: there is a family `S` of Gram matrices on `X` such that
  every `M` over `(X, Σ)` is equivalent over `X` to `W(S)`;
* `TopComb.IsKnotOrbitMap.exists_isHomeoOver`: `M` and `M'` are equivalent over `X`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module MulAction Matrix TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] in
/-- The orbit map `φ : M → X` as the projection of an `O(n)`-space over `X`. -/
theorem IsKnotOrbitMap.exists_spaceOver {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    {φ : M → X} (hφ : IsKnotOrbitMap n Z φ) :
    ∃ s : SpaceOver (knotStructure n ((𝓡∂ (k + 2 + 1)).boundary X) (Subtype.val '' Z)) M,
      ∀ p, s.proj p = φ p := by
  obtain ⟨e, he⟩ := hφ.toIsOrbitMap.exists_homeomorph
  refine ⟨⟨e, ?_⟩, he⟩
  rintro ⟨p⟩
  change knotStructure n _ _ (e (Quotient.mk _ p)) = _
  rw [he, ← hφ.orbitTypeOf_eq]
  rfl

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]

include I in
/-- **The topological type of the knot manifolds over a pair** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.10.2 (p. 285)). Let `(X, Σ)` be a pair with `Σ` connected and
`dim X ≥ 4`. There is a family `S` of Gram matrices such that all `O(n)`-knot manifolds over
`(X, Σ)` are equivalent over `X` to `W(S)`. -/
theorem IsKnotPair.exists_gramFamily (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n) :
    ∃ (S : C(X, gramCone))
      (hS : IsGramFamily ((𝓡∂ (k + 2 + 1)).boundary X) (Subtype.val '' Z) S),
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
        [MulAction (orthogonalGroup (Fin n) ℝ) M]
        [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]
        (s : SpaceOver (knotStructure n ((𝓡∂ (k + 2 + 1)).boundary X) (Subtype.val '' Z)) M),
        s.Equivalent (gramSpaceOver hn S (hS.knotStructure_eq (n := n))) := by
  classical
  have := h.contractible
  obtain ⟨c, hc, ⟨i1⟩, ⟨oB⟩⟩ := exists_boundaryData (k := k) (X := X)
  obtain ⟨i2, ⟨oA⟩⟩ := h.orientable
  have : SecondCountableTopology X := secondCountableTopology_of_chartedSpace k X
  have hcl : IsClosed ((𝓡∂ (k + 2 + 1)).boundary X) :=
    (𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
  have : CompactSpace ((𝓡∂ (k + 2 + 1)).boundary X) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hZ : ConnectedSpace Z := isConnected_iff_connectedSpace.1 h.connected
  have hcard : 2 ^ (Nat.card (ConnectedComponents Z) - 1) = 1 := by
    have h1 : Nat.card (ConnectedComponents Z) = 1 := by
      have : Subsingleton (ConnectedComponents Z) := inferInstance
      exact Nat.card_unique
    rw [h1]
    rfl
  have hi : ∀ b, b ∉ Z → (⟨Subtype.val, continuous_subtype_val⟩ :
      C((𝓡∂ (k + 2 + 1)).boundary X, X)) b ∈ (𝓡∂ (k + 2 + 1)).boundary X \ Subtype.val '' Z :=
    fun b hb ↦ ⟨b.2, fun ⟨a, ha, hab⟩ ↦ hb (Subtype.ext hab ▸ ha)⟩
  obtain ⟨M₀, _, _, _, _, _, _, _, φ₀, -, hφ₀⟩ := h.exists_isKnotOrbitMap hk hn I
  have hsm : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
      [MulAction (orthogonalGroup (Fin n) ℝ) M]
      [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M],
      IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M := by
    intro M _ _ _ _ _ _ _
    have : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * n + k))) M
    exact isLocallySmooth_of_contMDiffSMul I (𝓡 (2 * n + k)) _ M
  obtain ⟨s₀, -⟩ := hφ₀.exists_spaceOver
  have : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M₀ :=
    ContMDiffSMul.continuousSMul (I := I) (I' := 𝓡 (2 * n + k)) ∞
  have hf := ((c.isLocallySmooth_iff_along h.isClosed hc Subtype.range_coe rfl hi oB oA hn s₀).1
    (hsm M₀)).1
  obtain ⟨S, hS, -, hS'⟩ := c.exists_locallySmooth_classes_along h.isClosed hc Subtype.range_coe
    rfl oB oA hn hk hf
  let j₀ : Fin (2 ^ (Nat.card (ConnectedComponents Z) - 1)) := ⟨0, by rw [hcard]; exact one_pos⟩
  have hj : ∀ j, j = j₀ := fun j ↦ Fin.ext (by have := j.2; omega)
  refine ⟨S j₀, hS j₀, fun M _ _ _ _ _ _ _ s ↦ ?_⟩
  have : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M :=
    ContMDiffSMul.continuousSMul (I := I) (I' := 𝓡 (2 * n + k)) ∞
  obtain ⟨j, hj', -⟩ := hS' M s (hsm M)
  rwa [hj j] at hj'

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M']
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M'] {φ' : M' → X}

include I in
/-- **Knot manifolds over a pair are equivalent over `X`** as `O(n)`-spaces (Bredon, *Introduction
to Compact Transformation Groups*, Theorem V.10.2 (p. 285)). -/
theorem IsKnotOrbitMap.exists_isHomeoOver (hφ : IsKnotOrbitMap n Z φ) (hφ' : IsKnotOrbitMap n Z φ')
    (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n) :
    ∃ f : M → M', IsHomeoOver (orthogonalGroup (Fin n) ℝ) φ φ' f := by
  obtain ⟨S, hS, hS'⟩ := h.exists_gramFamily I hk hn
  obtain ⟨s, hs⟩ := hφ.exists_spaceOver
  obtain ⟨s', hs'⟩ := hφ'.exists_spaceOver
  obtain ⟨θ, hθ⟩ := hS' M s
  obtain ⟨θ', hθ'⟩ := (hS' M' s').symm
  refine ⟨fun p ↦ θ' (θ p), ⟨θ'.continuous.comp θ.continuous, fun g p ↦ ?_, fun p ↦ ?_⟩,
    fun p ↦ θ.symm (θ'.symm p), θ.symm.continuous.comp θ'.symm.continuous, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [θ.map_smul, θ'.map_smul]
  · rw [← hs', hθ', hθ, hs]
  · change θ.symm (θ'.symm (θ' (θ p))) = p
    rw [θ'.symm_apply_apply, θ.symm_apply_apply]
  · change θ' (θ (θ.symm (θ'.symm p))) = p
    rw [θ.apply_symm_apply, θ'.apply_symm_apply]

end TopComb
