module

public import TopComb.CircleBoundaryIndex.BoundaryAverage
public import TopComb.TransformationGroups.SmoothKnots.EmbeddedExtension
public import TopComb.TransformationGroups.SmoothActions.SmoothTube
public import TopComb.TransformationGroups.CompactSmoothEmbedding
public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.TubularNeighborhood
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# Equivariant retractions onto submanifolds of manifolds with boundary

Let `G` be a compact Lie group and `j : N → X` an equivariant smooth embedding of a closed smooth
`G`-manifold in a smooth `G`-manifold with boundary, for instance as the boundary of `X`.

* `TopComb.IsSmoothlyEmbedded.of_isSmoothEmbedding`: smooth embeddings in a manifold with boundary
  have smooth local retractions.
* `TopComb.exists_equivariant_collar_extension`: an equivariant smooth map from `N` to an orthogonal
  representation extends to an equivariant smooth map on `X`.
* `TopComb.exists_equivariant_boundaryRetraction`: there is an equivariant smooth retraction of an
  open invariant neighbourhood of `j(N)` to `N`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module Filter MeasureTheory TauCeti

open scoped ContDiff Manifold

namespace TopComb

/-- **Smooth embeddings have smooth local retractions**, also if the ambient manifold has a
boundary. -/
theorem IsSmoothlyEmbedded.of_isSmoothEmbedding {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y] {j : Y → N}
    (h : IsSmoothEmbedding 𝓘(ℝ, K) IN ∞ j) :
    IsSmoothlyEmbedded K IN j where
  isInducing := h.isEmbedding.isInducing
  contMDiff := h.contMDiff
  exists_retractionOn y := by
    obtain ⟨V, hV, hy, r, hr, hrj⟩ :=
      (h.isImmersion.isImmersionAt y).exists_contMDiffOn_retraction h.isEmbedding
    exact ⟨r, V, hV, hy, hr, hrj⟩

section Equivariant

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [MulAction G X] [ContMDiffSMul I (𝓡∂ (m + 1)) ∞ G X]
  {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T2Space N] [CompactSpace N] [MulAction G N] [ContMDiffSMul I (𝓡 k) ∞ G N]
  {j : N → X}

include I in
omit [IsManifold (𝓡 k) ∞ N] [T2Space N] [ContMDiffSMul I (𝓡 k) ∞ G N] in
/-- **Equivariant extensions.** An equivariant smooth map from a closed `G`-manifold `N` to an
orthogonal representation extends along an equivariant smooth embedding `N → X`. -/
theorem exists_equivariant_collar_extension
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin k)) (𝓡∂ (m + 1)) j)
    (hjG : ∀ (g : G) y, j (g • y) = g • j y) {n : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ}
    (hρ : Continuous ρ) {θ : N → EuclideanSpace ℝ (Fin n)} (hθ : ContMDiff (𝓡 k) (𝓡 n) ∞ θ)
    (hθG : ∀ (g : G) y, θ (g • y) = orthogonalOp ρ g (θ y)) :
    ∃ h : X → EuclideanSpace ℝ (Fin n), ContMDiff (𝓡∂ (m + 1)) (𝓡 n) ∞ h ∧
      (∀ y, h (j y) = θ y) ∧ ∀ (g : G) x, h (g • x) = orthogonalOp ρ g (h x) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨h₀, hh₀, hh₀j⟩ :=
    hj.exists_extension (isCompact_range hj.contMDiff.continuous).isClosed hθ
  let F : X → G → EuclideanSpace ℝ (Fin n) := fun x g ↦ orthogonalOp ρ g⁻¹ (h₀ (g • x))
  have h1 : ContMDiff ((𝓡∂ (m + 1)).prod I) (𝓡 n) ∞ (uncurry F) :=
    (((contMDiff_orthogonalOp I ρ hρ).comp (contMDiff_inv I ∞)).comp contMDiff_snd).clm_apply
      (hh₀.comp ((contMDiff_smul (I := I) (I' := 𝓡∂ (m + 1)) (n := ∞)).comp
        (contMDiff_snd.prodMk contMDiff_fst)))
  have hint : ∀ x, Integrable (F x) (haarProb G) := fun x ↦
    (h1.continuous.comp (Continuous.prodMk continuous_const
      continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨fun x ↦ ∫ g, F x g ∂haarProb G, contMDiff_integral_of_boundary h1, fun y ↦ ?_,
    fun a x ↦ ?_⟩
  · have h2 : ∀ g : G, F (j y) g = θ y := fun g ↦ by
      change orthogonalOp ρ g⁻¹ (h₀ (g • j y)) = θ y
      rw [← hjG, hh₀j, hθG, ← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]
      rfl
    simp [h2]
  · have h2 : ∀ g : G, F (a • x) g = orthogonalOp ρ a (F x (g * a)) := fun g ↦ by
      change orthogonalOp ρ g⁻¹ (h₀ (g • a • x)) =
        orthogonalOp ρ a (orthogonalOp ρ (g * a)⁻¹ (h₀ ((g * a) • x)))
      rw [← orthogonalOp_mul_apply, mul_inv_rev, mul_inv_cancel_left, mul_smul]
    simp only [h2]
    rw [ContinuousLinearMap.integral_comp_comm _ ((hint x).comp_mul_right a),
      integral_mul_right_eq_self (F x) a]

include I in
/-- **Equivariant retractions.** Let `j : N → X` be an equivariant smooth embedding of a closed
`G`-manifold. There are an open invariant neighbourhood `O` of `j(N)` and a smooth equivariant map
`r` on `O` to `N` with `r ∘ j = id`. -/
theorem exists_equivariant_boundaryRetraction [Nonempty N] [I.Boundaryless]
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin k)) (𝓡∂ (m + 1)) j)
    (hjG : ∀ (g : G) y, j (g • y) = g • j y) :
    ∃ (O : Set X) (r : X → N), IsOpen O ∧ range j ⊆ O ∧ (∀ (g : G), ∀ x ∈ O, g • x ∈ O) ∧
      ContMDiffOn (𝓡∂ (m + 1)) (𝓡 k) ∞ r O ∧ (∀ y, r (j y) = y) ∧
      ∀ (g : G), ∀ x ∈ O, r (g • x) = g • r x := by
  classical
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin k)) N
  obtain ⟨n, ρ, θ, hρ, hθ, hθG⟩ := exists_equivariant_smoothEmbedding I (𝓡 k) (G := G) (M := N)
  obtain ⟨h, hh, hhj, hhG⟩ := exists_equivariant_collar_extension I hj hjG hρ hθ.contMDiff hθG
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  obtain ⟨W, hW, -, hWG, r, hr, hrθ, hrG⟩ := exists_equivariant_retraction I (G := G)
    (V := EuclideanSpace ℝ (Fin n)) (fun g v ↦ norm_orthogonalOp_apply ρ g v)
    (f := ⟨θ, hθG⟩) hθ isOpen_univ (subset_univ _)
  let y₀ : N := Classical.arbitrary N
  refine ⟨h ⁻¹' W, fun x ↦ if hx : h x ∈ W then r ⟨h x, hx⟩ else y₀,
    W.isOpen.preimage hh.continuous, ?_, fun g x hx ↦ ?_, ?_, fun y ↦ ?_, fun g x hx ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [mem_preimage, hhj]
    exact hW y
  · rw [mem_preimage, hhG]
    exact hWG g _ hx
  · let O : TopologicalSpace.Opens X := ⟨h ⁻¹' W, W.isOpen.preimage hh.continuous⟩
    intro x hx
    refine ((contMDiffAt_subtype_iff (U := O) (x := ⟨x, hx⟩)).1 ?_).contMDiffWithinAt
    have h1 : ContMDiff (𝓡∂ (m + 1)) (𝓡 n) ∞ fun z : O ↦ (⟨h z, z.2⟩ : W) :=
      (ContMDiff.subtypeVal_comp_iff W _).1 (hh.comp contMDiff_subtype_val)
    refine ((hr.comp h1) ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    exact dite_eq_left (show h z ∈ W from z.2)
  · have h1 : h (j y) ∈ W := by rw [hhj]; exact hW y
    simp only [h1, dite_true]
    exact (congrArg r (Subtype.ext (hhj y))).trans (hrθ y)
  · have h1 : h (g • x) ∈ W := by rw [hhG]; exact hWG g _ hx
    have h2 : h x ∈ W := hx
    simp only [h1, h2, dite_true]
    exact (congrArg r (Subtype.ext (hhG g x))).trans (hrG g ⟨h x, hx⟩)

end Equivariant

end TopComb
