module

public import TopComb.TransformationGroups.SmoothKnots.NearFixedPoints
public import TopComb.TransformationGroups.SmoothKnots.SpecialPart
public import TopComb.TransformationGroups.SmoothKnots.TopologicalEquivalence

/-!
# The uniqueness part of Theorem VI.7.2

* `TopComb.IsKnotOrbitMap.exists_diffeomorph`: two `O(n)`-knot manifolds over the same pair `(X, Σ)`
  are equivariantly diffeomorphic (G. E. Bredon, *Introduction to Compact Transformation Groups*,
  Academic Press, 1972, Theorem VI.7.2 (p. 335), see pp. 335-337);
* `TopComb.IsKnotOrbitMap.exists_diffeomorph_of_pair`: the same for diffeomorphic pairs.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Manifold Topology

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M']
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M'] {φ' : M' → X}

include I

/-- The case in which the base tubes agree near `Σ` up to a rotation. -/
theorem IsKnotOrbitMap.exists_diffeomorph_of_rotation (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z φ') (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n)
    {N : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
    {N' : Type} [TopologicalSpace N'] [Nonempty N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
    {τ' : FramePair n × N' → M'} {κ' : (ℝ × ℂ) × N' → X} (hτ : IsKnotTube Z φ τ κ)
    (hτ' : IsKnotTube Z φ' τ' κ') (hr : AgreesUpToRotation Z κ κ') :
    ∃ f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p) ∧
      ∃ g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X,
        (∀ x ∈ (Subtype.val '' Z : Set X), g x = x) ∧ ∀ p, φ' (f p) = g (φ p) := by
  obtain ⟨g, c, r, hgZ, hc, hc1, hr, hκ⟩ := hr
  have hg : g '' (Subtype.val '' Z) = Subtype.val '' Z := by
    refine (image_congr hgZ).trans (image_id' _)
  have hφ₁ := hφ.comp_diffeomorph g hg
  have hτ₁ := hτ.comp_diffeomorph g hg
  obtain ⟨u, hu⟩ := hφ₁.exists_isHomeoOver I hφ' h hk hn
  obtain ⟨u', A, hu', hA, hZA, huA, v, hv, hvu⟩ := hτ₁.exists_isMapOver_near hτ'
    hφ₁.toIsOrbitMap hφ'.toIsOrbitMap hn hu.toIsMapOver hc hc1 hr hκ
  have hu₁ := hu.of_isMapOver I (𝓡 (2 * n + k)) hφ₁.toIsOrbitMap hφ'.toIsOrbitMap hu'
  obtain ⟨f, hf, hfφ⟩ := hφ₁.exists_diffeomorph_of_near I hφ' h.isClosed hn hu₁ hA hZA huA
    fun v' hv' ↦ by
      obtain ⟨v₁, -, hv₁, hv₂⟩ := hu₁.exists_inverse
      refine hv.congr fun x hx ↦ ?_
      have h1 : v' x = v₁ x := by
        rw [← hv₂ x, hv', hv₂]
      have h2 : g (φ (v₁ x)) ∈ A := by
        have h3 := hu₁.comp_eq (v₁ x)
        rw [hv₂] at h3
        rw [← Function.comp_apply (f := g), ← h3]
        exact hx
      have h3 := hvu _ h2
      rw [hv₂] at h3
      rw [h1, h3]
  exact ⟨f, hf, g, hgZ, hfφ⟩

/-- **Uniqueness of knot manifolds over a pair** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.7.2 (p. 335)): two `O(n)`-knot manifolds with the same pair `(X, Σ)` are
equivariantly diffeomorphic. The diffeomorphism can be chosen such that it induces on `X` a
diffeomorphism that fixes the points of `Σ`. -/
theorem IsKnotOrbitMap.exists_diffeomorph (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z φ') (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n) :
    ∃ f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p) ∧
      ∃ g : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X,
        (∀ x ∈ (Subtype.val '' Z : Set X), g x = x) ∧ ∀ p, φ' (f p) = g (φ p) := by
  obtain ⟨N, _, _, _, τ, κ, hτ⟩ := hφ.exists_tube
  obtain ⟨N', _, _, _, τ', κ', hτ'⟩ := hφ'.exists_tube
  have hb := hτ.isBaseTube hφ hn
  have hb' := hτ'.isBaseTube hφ' hn
  have hZc : IsCompact (Subtype.val '' Z : Set X) :=
    (((𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
      (M := X)).isClosedEmbedding_subtypeVal.isClosedMap _ h.isClosed).isCompact
  have hZ : IsConnected (Subtype.val '' Z : Set X) :=
    h.connected.image _ continuous_subtype_val.continuousOn
  have := hb.compactSpace hZc
  have := hb.connectedSpace hZ
  have := hb'.connectedSpace hZ
  have := hb.t2Space
  rcases hb.exists_rotation hb' with hr | hr
  · exact hφ.exists_diffeomorph_of_rotation I hφ' h hk hn hτ hτ' hr
  · exact hφ.exists_diffeomorph_of_rotation I hφ' h hk hn hτ (hτ'.comp_conj hb') hr

/-- **Knot manifolds over diffeomorphic pairs are equivariantly diffeomorphic** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.7.2 (p. 335)). -/
theorem IsKnotOrbitMap.exists_diffeomorph_of_pair {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X']
    {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')} {ψ : M' → X'} (hφ : IsKnotOrbitMap n Z φ)
    (hψ : IsKnotOrbitMap n Z' ψ) (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n)
    (e : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X')
    (he : e '' (Subtype.val '' Z) = Subtype.val '' Z') :
    ∃ f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
      ∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p := by
  have h1 : e.symm '' (Subtype.val '' Z') = Subtype.val '' Z := by
    rw [← he, ← image_comp]
    exact (image_congr fun x _ ↦ e.symm_apply_apply x).trans (image_id' _)
  obtain ⟨f, hf, -⟩ := hφ.exists_diffeomorph I (hψ.comp_diffeomorph e.symm h1) h hk hn
  exact ⟨f, hf⟩

end TopComb
