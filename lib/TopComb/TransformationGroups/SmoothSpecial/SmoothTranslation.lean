module

public import TopComb.TransformationGroups.SmoothSpecial.Rigidity
public import TopComb.TransformationGroups.SmoothApproximation.DiskBundleTranslation

/-!
# The condition of p. 326 and right translations

G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, assumes in
Section VI.6, p. 326, that `N(H) ∩ N(K)` acts smoothly on `G ×_K ℝⁿ` from the right, where
`s ∈ N(H) ∩ N(K)` maps `[g, c v₀]` to `[g s, c v₀]`. This file shows that it is equivalent to the
condition `TopComb.HasLinearConjugations` (`TopComb.hasLinearConjugations_iff`), and that it implies
the condition `TopComb.HasLinearSphereConjugations` used for special `G`-manifolds
(`TopComb.hasLinearSphereConjugations_of_isSmoothDiskBundleMap`).
-/

@[expose] public section

noncomputable section

open Set MulAction Topology Manifold

open scoped ContDiff Manifold

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G] {H K : Subgroup G} (hK : IsClosed (K : Set G)) {n : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ)
  {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
  (hH : ∀ k : K, orthogonalOp ρ k v = v ↔ (k : G) ∈ H) (ht : IsSphereTransitive ρ) (hHK : H ≤ K)

include hHK in
/-- **The condition of p. 326** (Bredon, *Introduction to Compact Transformation Groups*, Section
VI.6 and Exercise VI.15). All right translations of the disk bundle `G ×_K Dⁿ` by elements of
`N(H) ∩ N(K)` are smooth if and only if the maps `k v ↦ s⁻¹ k s v` of the unit sphere are linear. -/
theorem hasLinearConjugations_iff :
    letI := orthogonalDistribMulAction ρ
    haveI := smulCommClass_orthogonalDistribMulAction ρ
    HasLinearConjugations K H v ↔
      ∀ s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)),
        IsSmoothDiskBundleMap I hK ρ hρ (diskTranslation s (norm_orthogonalMulAction_smul ρ) hv hH
          fun u hu ↦ ht v u hv hu) := by
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hS : IsSphereRep K H v :=
    { isClosed := hK
      norm_smul := norm_orthogonalMulAction_smul ρ
      norm_eq_one := hv
      exists_smul_eq := fun u hu ↦ ht v u hv hu
      smul_eq_iff := hH
      le := hHK }
  refine forall_congr' fun s ↦ ?_
  rw [isSmoothDiskBundleMap_diskTranslation_iff I hK ρ hρ hv hH (fun u hu ↦ ht v u hv hu) hHK
    hS.isClosed_left s]
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨Θ, hΘ, -⟩ := ht.exists_linearIsometryEquiv (ht.comp_conjElementHom s) hv hv T hT
    exact ⟨Θ, fun k ↦ (hΘ _).trans (hT k)⟩
  · rintro ⟨T, hT⟩
    exact ⟨T.toLinearEquiv.toLinearMap, hT⟩

include hv hHK in
/-- If all right translations of the disk bundle `G ×_K Dⁿ` by elements of `N(H) ∩ N(K)` are smooth,
then the representation `ρ` satisfies the condition used for special `G`-manifolds. -/
theorem hasLinearSphereConjugations_of_isSmoothDiskBundleMap
    (h : letI := orthogonalDistribMulAction ρ
      haveI := smulCommClass_orthogonalDistribMulAction ρ
      ∀ s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)),
        IsSmoothDiskBundleMap I hK ρ hρ (diskTranslation s (norm_orthogonalMulAction_smul ρ) hv hH
          fun u hu ↦ ht v u hv hu)) : HasLinearSphereConjugations ρ := by
  let _ := orthogonalDistribMulAction ρ
  have hHe : H = (stabilizer K v).map K.subtype := by
    ext g
    constructor
    · exact fun hg ↦ ⟨⟨g, hHK hg⟩, (hH _).2 hg, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact (hH k).1 hk
  refine ⟨v, hv, ?_⟩
  have h1 := (hasLinearConjugations_iff I hK ρ hρ hv hH ht hHK).2 h
  subst hHe
  exact h1

end TopComb
