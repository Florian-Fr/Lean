module

public import TopComb.TransformationGroups.SmoothKnots.EmbeddedCharts
public import TopComb.TransformationGroups.SmoothActions.Submanifold
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The smooth structure of a submanifold

A subset `A` of a smooth manifold `M` that is a submanifold of dimension `d` near each of its points
(`TopComb.IsSubmanifoldAt`) is a smooth manifold of dimension `d`, smoothly embedded in `M`.

* `TopComb.exists_chartedSpace_of_isSubmanifoldAt`: the smooth structure.
* `TopComb.IsSmoothlyEmbedded.isSmoothEmbedding`: comparison with smooth embeddings.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module Filter

open scoped ContDiff Manifold

namespace TopComb

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {d : ℕ}

omit [FiniteDimensional ℝ EM] in
/-- A local diffeomorphism is a diffeomorphism of open sets near the point. -/
theorem exists_partialDiffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt IM I ∞ f x) :
    ∃ Φ : PartialDiffeomorph IM I M N ∞, x ∈ Φ.source ∧ EqOn f Φ Φ.source := by
  refine ⟨hf.localInverse.symm, hf.localInverse_mem_target, fun z hz ↦ ?_⟩
  have h1 := hf.localInverse.symm.map_source hz
  have h2 := hf.localInverse_right_inv h1
  have h3 : hf.localInverse (hf.localInverse.symm z) = z := hf.localInverse.symm.left_inv hz
  exact (congrArg f h3).symm.trans h2

/-- The embedded chart of a submanifold. -/
theorem IsSubmanifoldAt.exists_isEmbeddedChart {A : Set M} {x : A}
    (h : IsSubmanifoldAt IM A x d) :
    ∃ c : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin d)), x ∈ c.source ∧
      IsEmbeddedChart IM (Subtype.val : A → M) c := by
  classical
  obtain ⟨f, L, hf, hL, hA⟩ := h
  obtain ⟨Φ, hxΦ, hfΦ⟩ := exists_partialDiffeomorph hf
  have hΦs : ∀ᶠ z in 𝓝 (x : M), z ∈ Φ.source := Φ.open_source.mem_nhds hxΦ
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (hA.and hΦs)
  have hUs : U ⊆ Φ.source := fun z hz ↦ (hU hz).2
  have hUA : ∀ z ∈ U, z ∈ A ↔ Φ z ∈ L := fun z hz ↦ by
    rw [(hU hz).1, hfΦ (hUs hz)]
  let e : L ≃L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [hL, finrank_euclideanSpace_fin])
  obtain ⟨P, hP⟩ := L.exists_isCompl
  let pr : EM →L[ℝ] L := LinearMap.toContinuousLinearMap (L.projectionOnto P hP)
  have hpr : ∀ v : L, pr v = v := fun v ↦ L.projectionOnto_apply_left hP v
  have hcΦ : ContinuousOn Φ U := (Φ.contMDiffOn_toFun.mono hUs).continuousOn
  have hcΦ' : ContinuousOn Φ.symm Φ.target := Φ.contMDiffOn_invFun.continuousOn
  have hO : IsOpen (Φ.target ∩ Φ.symm ⁻¹' U) := hcΦ'.isOpen_inter_preimage Φ.open_target hUo
  let i : EuclideanSpace ℝ (Fin d) → EM := fun u ↦ e.symm u
  have hi : ContDiff ℝ ∞ i := (L.subtypeL.comp e.symm.toContinuousLinearMap).contDiff
  let S : Set EM := Φ.target ∩ Φ.symm ⁻¹' U
  let T : Set (EuclideanSpace ℝ (Fin d)) := i ⁻¹' S
  have hTA : ∀ u ∈ T, Φ.symm (i u) ∈ A := fun u hu ↦ by
    rw [hUA _ hu.2]
    have : Φ (Φ.symm (i u)) = i u := Φ.right_inv hu.1
    rw [this]
    exact (e.symm u).2
  let back : EuclideanSpace ℝ (Fin d) → A := fun u ↦ if h : u ∈ T then ⟨_, hTA u h⟩ else x
  have hback : ∀ u ∈ T, (back u : M) = Φ.symm (i u) := fun u hu ↦ by
    simp only [back, dite_eq_left hu]
  have hΦL : ∀ a : A, (a : M) ∈ U → i (e (pr (Φ a))) = Φ a := fun a ha ↦ by
    have h1 := hpr ⟨Φ a, (hUA a ha).1 a.2⟩
    simp only [i]
    rw [h1, e.symm_apply_apply]
  let c : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun a ↦ e (pr (Φ a))
      invFun := back
      source := Subtype.val ⁻¹' U
      target := T
      map_source' := fun a ha ↦ by
        change i (e (pr (Φ a))) ∈ Φ.target ∩ Φ.symm ⁻¹' U
        rw [hΦL a ha]
        exact ⟨Φ.map_source (hUs ha), by
          rw [mem_preimage, show Φ.symm (Φ a) = a from Φ.left_inv (hUs ha)]
          exact ha⟩
      map_target' := fun u hu ↦ by
        rw [mem_preimage, hback u hu]
        exact hu.2
      left_inv' := fun a ha ↦ by
        have h1 : e (pr (Φ a)) ∈ T := by
          change i (e (pr (Φ a))) ∈ Φ.target ∩ Φ.symm ⁻¹' U
          rw [hΦL a ha]
          exact ⟨Φ.map_source (hUs ha), by
            rw [mem_preimage, show Φ.symm (Φ a) = a from Φ.left_inv (hUs ha)]
            exact ha⟩
        refine Subtype.ext ?_
        rw [hback _ h1, hΦL a ha]
        exact Φ.left_inv (hUs ha)
      right_inv' := fun u hu ↦ by
        have h1 : Φ (Φ.symm (i u)) = i u := Φ.right_inv hu.1
        change e (pr (Φ (back u))) = u
        rw [hback u hu, h1, show pr (i u) = e.symm u from hpr _, e.apply_symm_apply]
      open_source := hUo.preimage continuous_subtype_val
      open_target := hO.preimage hi.continuous
      continuousOn_toFun := e.continuous.comp_continuousOn (pr.continuous.comp_continuousOn
        (hcΦ.comp continuous_subtype_val.continuousOn fun a ha ↦ ha))
      continuousOn_invFun := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact (hcΦ'.comp hi.continuous.continuousOn
          fun u (hu : u ∈ T) ↦ hu.1).congr hback }
  refine ⟨c, hxU, ⟨?_, U, fun z ↦ e (pr (Φ z)), hUo, ?_, fun a ha ↦ ⟨ha, rfl⟩⟩⟩
  · exact (Φ.contMDiffOn_invFun.comp hi.contMDiff.contMDiffOn
      fun u (hu : u ∈ T) ↦ hu.1).congr hback
  · exact (e.contDiff.comp pr.contDiff).contMDiff.comp_contMDiffOn (Φ.contMDiffOn_toFun.mono hUs)

/-- **The smooth structure of a submanifold.** -/
theorem exists_chartedSpace_of_isSubmanifoldAt {A : Set M}
    (h : ∀ x ∈ A, IsSubmanifoldAt IM A x d) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) A, IsManifold (𝓡 d) ∞ A ∧
      IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin d)) IM (Subtype.val : A → M) :=
  exists_isSmoothlyEmbedded IsInducing.subtypeVal fun x ↦ (h x x.2).exists_isEmbeddedChart

/-- An injective smoothly embedded manifold is a smooth embedding. -/
theorem IsSmoothlyEmbedded.isSmoothEmbedding {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ, K) ∞ Y]
    [IM.Boundaryless] [IsManifold IM ∞ M] {j : Y → M} (h : IsSmoothlyEmbedded K IM j)
    (hj : Injective j) : IsSmoothEmbedding 𝓘(ℝ, K) IM ∞ j := by
  have : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun y ↦ ?_, ⟨h.isInducing, hj⟩⟩
  obtain ⟨ρ, hρ, hρj⟩ := h.exists_retraction y
  exact h.contMDiff.contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id isOpen_univ (mem_univ y)
    (by simp) (hρ.mdifferentiableAt (by simp)) hρj

end TopComb
