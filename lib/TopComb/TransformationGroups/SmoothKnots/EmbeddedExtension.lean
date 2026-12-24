module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import TopComb.TransformationGroups.SmoothKnots.EmbeddedCharts
public import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Extensions and retractions for embedded manifolds

Let `j : Y → N` be a smooth embedding of a manifold `Y` in a manifold `N`, possibly with
boundary.

* `TopComb.IsSmoothlyEmbedded.exists_extension`: smooth maps from a closed `Y` to a vector space
  extend to `N`.
* `TopComb.IsSmoothlyEmbedded.exists_smooth_retraction`: if `Y` is compact there is a smooth
  retraction of a neighbourhood of `j(Y)` to `Y`.
* `TopComb.isSmoothlyEmbedded_boundary`: the boundary of a manifold is smoothly embedded.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y] {j : Y → N}

/-- Composites of smoothly embedded manifolds. -/
theorem IsSmoothlyEmbedded.comp {K' : Type*} [NormedAddCommGroup K'] [NormedSpace ℝ K']
    {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace K' Y'] {i : Y' → Y}
    (h : IsSmoothlyEmbedded K IN j) (hi : IsSmoothlyEmbedded K' 𝓘(ℝ, K) i) :
    IsSmoothlyEmbedded K' IN (j ∘ i) where
  isInducing := h.isInducing.comp hi.isInducing
  contMDiff := h.contMDiff.comp hi.contMDiff
  exists_retractionOn y := by
    obtain ⟨ρ, W, hW, hy, hρ, hρj⟩ := h.exists_retractionOn (i y)
    obtain ⟨σ, V, hV, hy', hσ, hσi⟩ := hi.exists_retractionOn y
    obtain ⟨O, hO, hOV⟩ := h.isInducing.isOpen_iff.1 hV
    have hO' : ∀ z, j z ∈ O ↔ z ∈ V := fun z ↦ by rw [← hOV, mem_preimage]
    refine ⟨σ ∘ ρ, O ∩ (W ∩ ρ ⁻¹' V), hO.inter (hρ.continuousOn.isOpen_inter_preimage hW hV),
      ⟨(hO' _).2 hy', hy, ?_⟩, hσ.comp (hρ.mono fun z hz ↦ hz.2.1) fun z hz ↦ hz.2.2,
      fun y' hz ↦ ?_⟩
    · rw [mem_preimage, Function.comp_apply, hρj _ hy]
      exact hy'
    · have h1 : ρ (j (i y')) = i y' := hρj _ hz.2.1
      change σ (ρ (j (i y'))) = y'
      rw [h1]
      exact hσi y' ((hO' _).1 hz.1)

section Global

variable [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **Extension of smooth maps** from a closed embedded manifold. -/
theorem IsSmoothlyEmbedded.exists_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsSmoothlyEmbedded K IN j) (hc : IsClosed (range j)) {f : Y → F}
    (hf : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, F) ∞ f) :
    ∃ g : N → F, ContMDiff IN 𝓘(ℝ, F) ∞ g ∧ ∀ y, g (j y) = f y := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) IN
    (t := fun x ↦ {c : F | ∀ y, j y = x → c = f y}) (fun x ↦ by
      intro a ha b hb s t _ _ hst y hy
      rw [ha y hy, hb y hy, ← add_smul, hst, one_smul]) (by
      intro x
      by_cases hx : x ∈ range j
      · obtain ⟨y, rfl⟩ := hx
        obtain ⟨ρ, W, hW, hy, hρ, hρj⟩ := h.exists_retractionOn y
        refine ⟨W, hW.mem_nhds hy, f ∘ ρ, hf.comp_contMDiffOn hρ, ?_⟩
        rintro _ hz y' rfl
        rw [Function.comp_apply, hρj y' hz]
      · exact ⟨(range j)ᶜ, hc.isOpen_compl.mem_nhds hx, fun _ ↦ 0, contMDiffOn_const,
          fun z hz y hy ↦ (hz ⟨y, hy⟩).elim⟩)
  exact ⟨g, g.contMDiff, fun y ↦ hg (j y) y rfl⟩

/-- **Smooth retractions onto a compact embedded manifold**, on a neighbourhood. -/
theorem IsSmoothlyEmbedded.exists_smooth_retraction [FiniteDimensional ℝ K]
    [IsManifold 𝓘(ℝ, K) ∞ Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
    (h : IsSmoothlyEmbedded K IN j) :
    ∃ (O : Set N) (r : N → Y), IsOpen O ∧ range j ⊆ O ∧ ContMDiffOn IN 𝓘(ℝ, K) ∞ r O ∧
      ∀ y, r (j y) = y := by
  obtain ⟨n, ι, hι, hιc, hιd⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, K)) (M := Y)
  let ι' : SmoothEmbedding 𝓘(ℝ, K) (𝓡 n) ∞ Y (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨ι, hι⟩, ⟨hι.isImmersion_of_injective_mfderiv (by simp) hιd, hιc.isEmbedding⟩⟩
  obtain ⟨V, hV, hιV, -, r, hr, hrι⟩ := ι'.exists_contMDiffOn_retraction isOpen_univ
    (subset_univ _)
  obtain ⟨g, hg, hgj⟩ := h.exists_extension (isCompact_range h.contMDiff.continuous).isClosed hι
  refine ⟨g ⁻¹' V, r ∘ g, hV.preimage hg.continuous, ?_, hr.comp hg.contMDiffOn fun x hx ↦ hx,
    fun y ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [mem_preimage, hgj]
    exact hιV (mem_range_self y)
  · rw [Function.comp_apply, hgj]
    exact hrι y

end Global

/-- **The boundary of a smooth manifold with boundary is smoothly embedded.** -/
theorem isSmoothlyEmbedded_boundary {m : ℕ} (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X] :
    IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1))
      (Subtype.val : (𝓡∂ (m + 1)).boundary X → X) where
  isInducing := IsInducing.subtypeVal
  contMDiff := (contMDiff_iff_comp_subtypeVal_boundary (f := id)).1 contMDiff_id
  exists_retractionOn y := by
    have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary X) := isManifold_boundary X
    let c := chartAt (EuclideanSpace ℝ (Fin m)) y
    let p : X → EuclideanSpace ℝ (Fin m) := fun x ↦
      euclideanHalfSpaceBoundaryProj m (extChartAt (𝓡∂ (m + 1)) (y : X) x)
    let S := (chartAt (EuclideanHalfSpace (m + 1)) (y : X)).source
    have hp : ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ p S :=
      (euclideanHalfSpaceBoundaryProj m).contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt (I := 𝓡∂ (m + 1)) (x := (y : X)))
    have hpc : ∀ z : (𝓡∂ (m + 1)).boundary X, p z = c z := fun z ↦ by
      rw [show c z = _ from boundaryChartedSpace_chartAt_apply X y z]
      ext i
      simp only [p, euclideanHalfSpaceBoundaryProj_apply, EuclideanHalfSpace.boundaryProj_apply]
      rfl
    have hS : ∀ z : (𝓡∂ (m + 1)).boundary X, (z : X) ∈ S ↔ z ∈ c.source := fun z ↦ by
      rw [show c.source = _ from boundaryChartedSpace_chartAt_source X y]
      rfl
    have hSo : IsOpen S := (chartAt (EuclideanHalfSpace (m + 1)) (y : X)).open_source
    refine ⟨c.symm ∘ p, S ∩ p ⁻¹' c.target, hp.continuousOn.isOpen_inter_preimage hSo c.open_target,
      ⟨mem_chart_source _ _, ?_⟩, (contMDiffOn_chart_symm (I := 𝓡 m) (x := y)).comp
        (hp.mono inter_subset_left) fun x hx ↦ hx.2, fun z hz ↦ ?_⟩
    · rw [mem_preimage, hpc]
      exact mem_chart_target _ _
    · rw [Function.comp_apply, hpc]
      exact c.left_inv ((hS z).1 hz.1)

end TopComb
