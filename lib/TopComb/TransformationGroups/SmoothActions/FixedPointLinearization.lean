module

public import TopComb.TransformationGroups.SmoothActions.SliceRepresentation

/-!
# Bochner coordinates with prescribed first derivative

The differential of the slice map identifies the model representation with
the actual tangent representation. Precomposing by its inverse gives a chart
whose inverse has identity derivative at the origin.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]


include I in
/-- Smooth linearization in tangent coordinates at a fixed point. The tangent
space `TangentSpace IM x` is given by its model `EM`. The inverse chart is defined on the entire
tangent space and intertwines every differential with the corresponding action. -/
theorem exists_normalized_linearization (x : M) (hfix : ∀ g : G, g • x = x) :
    ∃ (U : Opens M) (hx : x ∈ U) (e : U ≃ₘ^∞⟮IM, 𝓘(ℝ, EM)⟯ EM),
      e ⟨x, hx⟩ = 0 ∧ (∀ (g : G) y, y ∈ U → g • y ∈ U) ∧
      (∀ g : G, ∀ v : EM,
        (e.symm (mfderiv IM IM (fun y : M => g • y) x v) : M) = g • (e.symm v : M)) ∧
      ∀ v : EM, mfderiv 𝓘(ℝ, EM) IM (fun w => (e.symm w : M)) 0 v = v := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  let V := EuclideanSpace ℝ (Fin m)
  let f := fun v : V => φ (TwistedProduct.mk 1 v)
  have hloc := hφ.isLocalDiffeomorph_mk_one hfix
  have hi : Injective f := hφ.injective.comp TwistedProduct.mk_one_injective
  obtain ⟨D, hD, hact⟩ := hφ.exists_equiv_tangentSpace hfix h0
  let A : V ≃L[ℝ] EM := D
  let ψ := A.symm.toDiffeomorph.trans (hloc.diffeomorphOfInjective hi)
  have hψ (v : EM) : (ψ v : M) = f (A.symm v) := by
    rw [show ψ v = hloc.diffeomorphOfInjective hi (A.symm v) from rfl]
    exact hloc.coe_diffeomorphOfInjective_apply hi _
  have hz : (ψ 0 : M) = x := by
    rw [hψ, map_zero]
    exact h0
  have he (g : G) (v : EM) :
      (ψ (mfderiv IM IM (fun y : M => g • y) x v) : M) = g • (ψ v : M) := by
    let a : stabilizer G x := ⟨g, hfix g⟩
    have ha : A (a • A.symm v) = mfderiv IM IM (fun y : M => g • y) x v := by
      have h := hact a (A.symm v)
      change A _ = isotropyTangentRepresentation I IM G x a (A (A.symm v)) at h
      rw [A.apply_symm_apply] at h
      exact h.trans (isotropyTangentRepresentation_apply_eq_mfderiv I IM G x a v)
    rw [← ha, hψ, hψ, A.symm_apply_apply]
    unfold f
    rw [TwistedProduct.mk_one_smul, hφ.equivariant]
  have hx : x ∈ hloc.image := (congrArg (fun y => y ∈ hloc.image) hz).mp (ψ 0).property
  refine ⟨hloc.image, hx, ψ.symm, ?_, ?_, he, ?_⟩
  · exact ψ.symm_apply_eq.mpr (Subtype.ext hz.symm)
  · intro g y hy
    obtain ⟨v, hv⟩ := ψ.surjective ⟨y, hy⟩
    change ψ v = ⟨y, hy⟩ at hv
    have h := he g v
    rw [hv] at h
    rw [← h]
    exact Subtype.property _
  · intro v
    have ht : (fun w => (ψ.symm.symm w : M)) = f ∘ A.symm := funext hψ
    refine (congrArg (fun F : EM → M => (mfderiv 𝓘(ℝ, EM) IM F 0 v : EM)) ht).trans ?_
    change (mfderiv 𝓘(ℝ, EM) IM (f ∘ A.symm) 0 v : EM) = v
    rw [mfderiv_comp (g := f) (f := ⇑A.symm) 0 (hloc.contMDiff.mdifferentiable (by simp) _)
      (A.symm.toDiffeomorph.contMDiff.mdifferentiable (by simp) _)]
    change (mfderiv 𝓘(ℝ, V) IM f (A.symm 0)
      (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, V) A.symm 0 v) : EM) = v
    rw [mfderiv_eq_fderiv, A.symm.fderiv, map_zero]
    exact (hD (A.symm v)).symm.trans (A.apply_symm_apply v)

end TopComb
