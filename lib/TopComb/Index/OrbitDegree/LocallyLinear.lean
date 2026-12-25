module

public import TopComb.Index.OrbitDegree.TypeSum
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.TubeExistence

/-!
# Smooth actions of finite groups are locally linear

A locally smooth action of a finite group in the sense of Bredon, *Introduction to Compact
Transformation Groups*, IV.1 (`TopComb.IsLocallySmooth`), has a linear tube at each point. In
particular the smooth actions of finite groups on closed manifolds have linear tubes.

* `TopComb.IsLocallySmooth.isLocallyLinear`: locally smooth actions;
* `TopComb.OrbitDegree.isLocallyLinear_of_contMDiff`: smooth actions.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped ContDiff Manifold Pointwise

namespace TopComb

/-- The orthogonal operators of an orthogonal representation as linear isometries. -/
def orthogonalIsometryHom {L : Type*} [Group L] {m : ℕ}
    (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) :
    L →* (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) where
  toFun g :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (orthogonalOp ρ g) (orthogonalOp ρ g⁻¹)
        (by
          ext1 v
          change orthogonalOp ρ g (orthogonalOp ρ g⁻¹ v) = v
          rw [← mul_apply_eq_comp, ← orthogonalOp_mul, mul_inv_cancel, orthogonalOp_one]
          rfl)
        (by
          ext1 v
          change orthogonalOp ρ g⁻¹ (orthogonalOp ρ g v) = v
          rw [← mul_apply_eq_comp, ← orthogonalOp_mul, inv_mul_cancel, orthogonalOp_one]
          rfl)
      norm_map' := norm_orthogonalOp_apply ρ g }
  map_one' := by
    ext1 v
    change orthogonalOp ρ 1 v = v
    rw [orthogonalOp_one]
    rfl
  map_mul' g h := by
    ext1 v
    change orthogonalOp ρ (g * h) v = orthogonalOp ρ g (orthogonalOp ρ h v)
    rw [orthogonalOp_mul]
    rfl

/-- **Locally smooth actions of finite groups have linear tubes.** -/
theorem IsLocallySmooth.isLocallyLinear {G M : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [TopologicalSpace M] [MulAction G M]
    [ContinuousConstSMul G M] (h : IsLocallySmooth G M) : OrbitDegree.IsLocallyLinear G M := by
  have : ContinuousSMul G M := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  have : CompactSpace G := Finite.compactSpace
  intro a
  obtain ⟨S, hS⟩ := h a
  obtain ⟨m, ρ, e, -, he, h0⟩ := hS.exists_zero
  have hSo : IsOpen S := by
    have := hS.isSlice.isOpen_smul (isOpen_discrete ({1} : Set G))
    rwa [singleton_smul, one_smul] at this
  refine ⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, inferInstance,
    { rep := orthogonalIsometryHom ρ
      e := ⟨fun v => (e.symm v : M), by fun_prop⟩
      isOpenEmbedding := hSo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
      apply_zero := by
        change (e.symm 0 : M) = a
        rw [← h0, e.symm_apply_apply]
      apply_smul := he }, fun g t t' hg => ?_⟩
  refine hS.isSlice.mem_stabilizer (e.symm t).2 ?_
  rw [show g • (e.symm t : M) = e.symm t' from hg]
  exact (e.symm t').2

namespace OrbitDegree

/-- **Smooth actions of finite groups are locally linear.** Let a finite group act by smooth maps
on a second countable smooth manifold without boundary. There is a linear tube at each point. -/
theorem isLocallyLinear_of_contMDiff {G : Type*} [Group G] [Finite G] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) [J.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
    [ContMDiffConstSMul J ∞ G M] : IsLocallyLinear G M := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ G := IsManifold.of_discreteTopology _
  have : LieGroup (𝓡 0) ∞ G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have : ContMDiffSMul (𝓡 0) J ∞ G M := ⟨fun p => by
    refine (((contMDiff_const_smul (I := J) (n := ∞) p.1).comp
      contMDiff_snd) p).congr_of_eventuallyEq ?_
    have h : ∀ᶠ q : G × M in 𝓝 p, q.1 = p.1 :=
      continuous_fst.continuousAt.eventually (mem_nhds_discrete.2 rfl : {p.1} ∈ 𝓝 p.1)
    exact h.mono fun q hq => by simp [hq]⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 0) (I' := J) ∞
  exact (isLocallySmooth_of_contMDiffSMul (𝓡 0) J G M).isLocallyLinear

end OrbitDegree

end TopComb
