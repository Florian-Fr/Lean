module

public import TopComb.CircleBoundaryIndex.SphereFillings
public import TopComb.SemifreeCorollaries.WedgeFrames

@[expose] public section

/-!
# Manifolds without smooth circle actions

* `TopComb.SemifreeCorollaries.hasFraming_of_homotopyEquiv`: let `X` be a smooth manifold of
  dimension at least six which has the homotopy type of a wedge of spheres of dimension six. Then
  the sum of the tangent bundle and a trivial line bundle is trivial, for every smooth structure;
* `TopComb.SemifreeCorollaries.smul_eq_of_homotopyEquiv`: let `M` be a closed connected topological
  manifold of dimension twelve with nonzero index, and let `M` without a point have the homotopy
  type of a wedge of spheres of dimension six. Then, for every smooth structure on `M`, every smooth
  circle action on `M` is trivial.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Corollary VI.9.6 (p. 352).
-/

noncomputable section

open Set Topology Function Module Bundle TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace TopComb.SemifreeCorollaries

open FramedManifolds StageTangent

/-- **Framings of manifolds of the homotopy type of a wedge of spheres of dimension six**: for every
smooth structure on such a manifold `X` of dimension `d ≥ 6`, the sum of the tangent bundle and a
trivial line bundle is trivial. -/
theorem hasFraming_of_homotopyEquiv {d : ℕ} (hd : 6 ≤ d) {X : Type} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1 X] {J : Type}
    (e : ContinuousMap.HomotopyEquiv X (TopCat.sphereWedge.{0} fun _ : J => 6)) :
    HasFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) X (Fin 1 → ℝ)
      (EuclideanSpace ℝ (Fin d) × (Fin 1 → ℝ)) := by
  let T : X → Type := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let L : X → Type := Bundle.Trivial X (Fin 1 → ℝ)
  have h1 : ∀ x, IsTopologicalAddGroup ((T ×ᵇ L) x) := fun x =>
    inferInstanceAs (IsTopologicalAddGroup (EuclideanSpace ℝ (Fin d) × (Fin 1 → ℝ)))
  have h2 : ∀ x, ContinuousSMul ℝ ((T ×ᵇ L) x) := fun x =>
    inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d) × (Fin 1 → ℝ)))
  obtain ⟨θ, hθ⟩ := (isTrivialAlong_of_homotopyEquiv (F := EuclideanSpace ℝ (Fin d) × (Fin 1 → ℝ))
    (E := T ×ᵇ L) (by simp; omega) e).exists_coordinates
  refine ⟨fun x => (θ x).toLinearMap, fun x => (θ x).bijective, hθ.comp
    (f := fun q : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) X × (Fin 1 → ℝ) =>
      (⟨q.1.proj, (q.1.2, q.2)⟩ : TotalSpace (EuclideanSpace ℝ (Fin d) × (Fin 1 → ℝ)) (T ×ᵇ L)))
    ?_⟩
  refine (FiberBundle.Prod.isInducing_diag _ T _ L).continuous_iff.2 (continuous_fst.prodMk ?_)
  exact (Bundle.Trivial.homeomorphProd X (Fin 1 → ℝ)).symm.continuous.comp
    (((FiberBundle.continuous_proj _ T).comp continuous_fst).prodMk continuous_snd)

/-- **Manifolds without smooth circle actions.** Let `M` be a closed connected topological manifold
of dimension twelve such that `M` without a point has the homotopy type of a wedge of spheres of
dimension six. If the index of `M` is not zero, then, for every smooth structure on `M`, every
smooth circle action on `M` is trivial. -/
theorem smul_eq_of_homotopyEquiv {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {J : Type} (y₀ : M)
    (e : ContinuousMap.HomotopyEquiv ↥({y₀}ᶜ : Set M) (TopCat.sphereWedge.{0} fun _ : J => 6))
    {hm : 2 * 3 + 2 * 3 = 10 + 2} {μ : AbsH ℝ M (10 + 2) →ₗ[ℝ] ℝ}
    (hμ : FramedManifolds.cupIndex hm μ ≠ 0)
    [ChartedSpace (EuclideanSpace ℝ (Fin (10 + 2))) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (10 + 2))) ∞ M] [MulAction Circle M]
    [ContMDiffSMul (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (10 + 2))) ∞ Circle M] (g : Circle) (y : M) :
    g • y = y := by
  by_contra h
  let U : Opens M := ⟨{y₀}ᶜ, isOpen_compl_singleton⟩
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (10 + 2))) M
  have : LocallyCompactSpace U := U.2.locallyCompactSpace
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (10 + 2))) 1 U := .of_le (n := ∞) (by simp)
  exact hμ (FramedManifolds.cupIndex_eq_zero_of_connected (U := U) three_ne_zero ⟨g, y, h⟩ rfl
    (hasFraming_of_homotopyEquiv (by norm_num) (X := U) e) hm μ)

end TopComb.SemifreeCorollaries
