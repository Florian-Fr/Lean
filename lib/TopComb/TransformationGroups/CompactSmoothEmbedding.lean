module

public import TopComb.TransformationGroups.SmoothApproximation.EquivariantEmbedding
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-! # Smooth equivariant embedding of a compact manifold -/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti TopologicalSpace Filter

open scoped ContDiff Manifold

namespace TopComb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I in
/-- For a compact smooth manifold the embedding takes all of the manifold into a
single finite-dimensional orthogonal representation. -/
theorem exists_equivariant_smoothEmbedding [CompactSpace M] :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (θ : M → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ IsSmoothEmbedding IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ θ ∧
      ∀ (g : G) x, θ (g • x) = orthogonalOp ρ g (θ x) := by
  obtain ⟨m, ρ, θ, hρ, _, heq, _, U, hU, _, hθ⟩ :=
    exists_equivariant_embedding_near_compact I IM (G := G) (M := M) isCompact_univ
      (fun _ _ _ ↦ trivial) isOpen_univ (fun _ _ _ ↦ trivial) Subset.rfl
  let e : M ≃ₘ^∞⟮IM, IM⟯ U :=
    { toFun := fun x ↦ ⟨x, hU (mem_univ x)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_id
      contMDiff_invFun := contMDiff_subtype_val }
  exact ⟨m, ρ, θ, hρ, isSmoothEmbedding_comp_diffeomorph e hθ, heq⟩

end TopComb
