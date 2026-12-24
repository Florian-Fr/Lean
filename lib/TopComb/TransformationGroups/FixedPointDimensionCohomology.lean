module

public import TopComb.BorelCech.CircleProjectiveDimension
public import TopComb.TransformationGroups.InvolutionFixedDegrees
public import TopComb.TransformationGroups.LocallySmoothDifferentiable

@[expose] public section

/-!
# The dimension of a component of the fixed point set from its cohomology

`TopComb.finrank_fixedTangentSubspace_eq_of_cohomology`: let a finite solvable group of odd order
act smoothly on a closed connected `ℤ`-orientable manifold `M`, and let `D` be a connected open and
closed part of the fixed point set. If `s` is the largest degree in which the Čech cohomology of `D`
with coefficients in `ℤ_p` is not zero, then the space of the fixed tangent vectors at each point of
`D` has dimension `s`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.2.1 (p. 175).
-/

noncomputable section

open Set Topology MulAction Function Module
open scoped Manifold ContDiff

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M]

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

include J in
/-- **The dimension of a component of the fixed point set from its cohomology**: let the finite
solvable group `G` of odd order act smoothly on the closed connected `ℤ`-orientable manifold `M`,
and let `D` be a connected open and closed part of the fixed point set. If `Ȟˢ(D; ℤ_p) ≠ 0` and
`Ȟⁱ(D; ℤ_p) = 0` for `i > s`, then the space of the fixed tangent vectors at every point of `D` has
dimension `s`. -/
theorem finrank_fixedTangentSubspace_eq_of_cohomology [Finite G] [Group.IsSolvable G]
    (hodd : Odd (Nat.card G)) {n : ℕ} (hM : Cech.IsLocallyEuclidean n M)
    (hO : Cech.IsOrientable ℤ n M) (p : ℕ) [Fact p.Prime] {D : Set (fixedPoints G M)}
    (hD : IsClopen D) (hDc : IsPreconnected D) {s : ℕ}
    (hs : Nontrivial (Cech.CohomologyGroup (ZMod p) D s))
    (hs' : ∀ i, s < i → Subsingleton (Cech.CohomologyGroup (ZMod p) D i))
    {x : fixedPoints G M} (hx : x ∈ D) :
    finrank ℝ (TauCeti.fixedTangentSubspace IM G (x : M)) = s := by
  have := hM.secondCountableTopology_of_compactSpace
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G :=
    isFiniteDimRealLieGroup_of_lieGroup J G
  have hsm : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  obtain ⟨r, -, hE, hE'⟩ := exists_isOrientable_connectedComponentIn_fixedPoints_of_odd
    (N := (univ : Set M)) isClopen_univ isPreconnected_univ
    (hM.homeomorph (Homeomorph.Set.univ M).symm) (hO.of_homeomorph (Homeomorph.Set.univ M))
    hodd hG (isLocallySmooth_of_contMDiffSMul J IM G M) x.2 (mem_univ _)
  have hDx : connectedComponent x = D :=
    (hD.connectedComponent_subset hx).antisymm (hDc.subset_connectedComponent hx)
  let φ : D ≃ₜ connectedComponentIn (fixedPoints G M) (x : M) :=
    (Homeomorph.setCongr hDx.symm).trans (connectedComponentHomeomorph x.2)
  have hE1 : Cech.IsLocallyEuclidean r D := hE.homeomorph φ.symm
  have hr : r = finrank ℝ (TauCeti.fixedTangentSubspace IM G (x : M)) := by
    obtain ⟨ψ, hψ, y, hy⟩ := Cech.isLocallyEuclidean_iff.1 hE1 ⟨x, hx⟩
    refine IsLocallyEuclideanAt.eq (x := x) ⟨Subtype.val ∘ ψ,
      hD.isOpen.isOpenEmbedding_subtypeVal.comp hψ, y, congrArg Subtype.val hy⟩ ?_
    exact isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul IM J x
  rw [← hr]
  have : CompactSpace (fixedPoints G M) :=
    isCompact_iff_compactSpace.1 TauCeti.isClosed_fixedPoints_of_continuousConstSMul.isCompact
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isClosed.isCompact
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1 hDc
  have : Nonempty D := ⟨⟨x, hx⟩⟩
  have hO1 : Cech.IsOrientable (ZMod p) r D := (hE'.of_homeomorph φ).zmod p hE1
  obtain ⟨e⟩ := hO1.nonempty_linearEquiv_of_compactSpace hE1
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · have := hs' r h
    exact not_subsingleton (ZMod p) e.symm.injective.subsingleton
  · have : Subsingleton (Cech.CohomologyGroup (ZMod p) D s) :=
      Cech.subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hE1 _ h
    exact not_subsingleton (Cech.CohomologyGroup (ZMod p) D s) this

end TopComb
