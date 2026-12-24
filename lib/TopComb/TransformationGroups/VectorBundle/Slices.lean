module

public import TopComb.TransformationGroups.SliceTheorem
public import TopComb.TransformationGroups.VectorBundle.Averaging

/-!
# Local triviality of equivariant vector bundles for compact Lie groups

A tube `G ×_H A ≅ U ⊆ X` gives a `G`-map `U → G/H` (`IsTube.exists_equivariantMap`). By the slice
theorem, every `G`-vector bundle over a completely regular Hausdorff `G`-space, `G` a compact Lie
group, is locally trivial
(`EquivariantVectorBundle.isLocallyTrivial_of_lieGroup`; compare T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, Corollary I.(9.3)).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

universe u v w t

open TwistedProduct

/-- A tube `φ : G ×_H A → X` gives a `G`-map from the open `G`-set `φ (G ×_H A)` to `G/H`. -/
theorem IsTube.exists_equivariantMap {G X A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] {H : Subgroup G}
    [TopologicalSpace A] [MulAction H A] {φ : TwistedProduct H A → X} {P : Set X}
    (h : IsTube φ P) : ∃ U : SubMulAction G X, IsOpen (U : Set X) ∧ P ⊆ U ∧
      Nonempty (EquivariantMap G U (G ⧸ H)) := by
  let U : SubMulAction G X :=
    { carrier := range φ
      smul_mem' := by
        rintro g _ ⟨z, rfl⟩
        exact ⟨g • z, h.equivariant g z⟩ }
  let e : TwistedProduct H A ≃ₜ range φ := h.isOpenEmbedding.isEmbedding.toHomeomorph
  refine ⟨U, h.isOpenEmbedding.isOpen_range, h.subset_range,
    ⟨⟨⟨fun x => TwistedProduct.twistedProj (e.symm x),
      TwistedProduct.continuous_twistedProj.comp e.symm.continuous⟩, fun g x => ?_⟩⟩⟩
  obtain ⟨z, rfl⟩ := e.surjective x
  have h1 : (g • (show U from e z) : U) = e (g • z) := Subtype.ext (h.equivariant g z).symm
  change TwistedProduct.twistedProj (e.symm (g • (show U from e z) : U)) = _
  rw [h1, Homeomorph.symm_apply_apply]
  change _ = g • TwistedProduct.twistedProj (e.symm (e z))
  rw [Homeomorph.symm_apply_apply]
  exact TwistedProduct.twistedProj_smul g z

namespace EquivariantVectorBundle

open scoped Manifold ContDiff

/-- **Local triviality for compact Lie groups** (tom Dieck, *Transformation Groups*,
Corollary I.(9.3)): for a compact Lie group `G`, every `G`-vector bundle over a completely regular
Hausdorff `G`-space is locally trivial. -/
theorem isLocallyTrivial_of_lieGroup {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
    {G : Type t} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [I.Boundaryless]
    {𝕜 : Type w} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [CompletelyRegularSpace X] [T2Space X] (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    E.IsLocallyTrivial := by
  have hcl : ∀ x : X, IsClosed (stabilizer G x : Set G) := fun x =>
    isClosed_singleton.preimage
      (continuous_id.smul continuous_const : Continuous fun g : G => g • x)
  refine E.isLocallyTrivial_of_tubes hcl (fun x => hasLocalSection_of_lieGroup I (hcl x))
    fun x => ?_
  obtain ⟨T, hT⟩ := exists_isTube_of_lieGroup (G := G) I x
  obtain ⟨U, hU, hP, hf⟩ := hT.exists_equivariantMap
  exact ⟨U, hU, hP (mem_orbit_self x), hf⟩

end EquivariantVectorBundle

end TopComb
