module

public import TopComb.EquivariantRetracts.Characterization
public import TopComb.EulerCharacteristicBundles.BundleRetracts
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.StrataEstimates

@[expose] public section

/-!
# Smooth manifolds with finitely many orbit types are `G`-ENRs

T. tom Dieck, *Transformation Groups*, II.(8.7), p. 158. Let `G` be a compact Lie group and `M` a
differentiable `G`-manifold with finitely many orbit types. Then `M` is a `G`-ENR.

* `IsLocallySmooth.isENR_fixedSubMulAction`: the fixed point sets of a locally smooth action on a
  finite-dimensional Hausdorff second countable space are Euclidean neighbourhood retracts, since
  they are locally Euclidean;
* `IsLocallySmooth.isGENR`: such a space with finitely many orbit types is a `G`-ENR;
* `isGENR_of_contMDiffSMul`: the statement for smooth actions on manifolds without boundary.

The proof combines the linear slices of smooth actions with Jaworowski's characterization of
`G`-ENRs (`isGENR_iff`), in place of an equivariant tubular neighbourhood of an embedded manifold.
-/

open Set Topology MulAction TopologicalSpace
open scoped ContDiff Manifold

namespace TopComb

section LocallySmooth

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X] [SecondCountableTopology X]

omit [ContinuousSMul G X] in
/-- **Fixed point sets of locally smooth actions** of a compact Lie group on a finite-dimensional
Hausdorff second countable space are Euclidean neighbourhood retracts. -/
theorem IsLocallySmooth.isENR_fixedSubMulAction [ContinuousSMul G X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {n : ℕ}
    (hdim : HasCoveringDimLE X n) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    IsENR (fixedSubMulAction K X) := by
  have := hX.metrizableSpace hG
  have hKX := hX.subgroup hG K hK
  have h (x : fixedSubMulAction K X) : ∃ W : Set (fixedSubMulAction K X), IsOpen W ∧ x ∈ W ∧
      IsENR W := by
    obtain ⟨U, k, hU, hxU, ⟨e⟩⟩ := hKX.exists_fixedPoints_homeomorph (x := (x : X))
      fun g ↦ x.2 g g.2
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, ?_⟩
    let e' : (Subtype.val ⁻¹' U : Set (fixedSubMulAction K X)) ≃ₜ (U ∩ fixedPoints K X : Set X) :=
      { toFun := fun y ↦ ⟨y.1.1, y.2, fun g ↦ y.1.2 g g.2⟩
        invFun := fun y ↦ ⟨⟨y.1, fun g hg ↦ y.2.2 ⟨g, hg⟩⟩, y.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine IsENR.of_homeomorph (X := EuclideanSpace ℝ (Fin k)) (Or.inr ?_) (e'.trans e).symm
    exact ⟨k, id, univ, id, .id, isOpen_univ, subset_univ _, continuousOn_id, fun _ ↦ rfl⟩
  choose W hW hxW hE using h
  have : SecondCountableTopology (fixedSubMulAction K X) :=
    (inferInstance : SecondCountableTopology (fixedSubMulAction K X : Set X))
  obtain ⟨T, hT, hTu⟩ := isOpen_iUnion_countable W hW
  have : Countable T := hT.to_subtype
  refine IsENR.of_countable_isOpen_cover (U := fun x : T ↦ W x) (fun x ↦ hW x) ?_
    (fun x ↦ hE x) (n := n) fun x ↦ ?_
  · rw [← biUnion_eq_iUnion T fun x _ ↦ W x, hTu]
    exact eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, hxW x⟩
  · exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).hasCoveringDimLE hdim

/-- **Locally smooth actions with finitely many orbit types**: a finite-dimensional Hausdorff
second countable space with a locally smooth action of a compact Lie group `G` with finitely many
orbit types is a `G`-ENR. -/
theorem IsLocallySmooth.isGENR (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) {n : ℕ} (hdim : HasCoveringDimLE X n)
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) : IsGENR G X :=
  (isGENR_iff hG).2 ⟨hX.metrizableSpace hG, inferInstance, ⟨n, hdim⟩,
    locallyCompactSpace_of_forall_isLocallyEuclideanAt (hX.exists_isLocallyEuclideanAt hG), hfin,
    fun x ↦ hX.isENR_fixedSubMulAction hG hdim (isClosed_stabilizer_of_continuousSMul x)⟩

end LocallySmooth

section Smooth

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)

include IX in
/-- A Hausdorff second countable manifold modelled on `E` has covering dimension at most
`dim E`. -/
theorem hasCoveringDimLE_of_modelWithCorners (M : Type*) [TopologicalSpace M] [ChartedSpace HX M]
    [T2Space M] [SecondCountableTopology M] : HasCoveringDimLE M (Module.finrank ℝ EX) := by
  have := IX.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace HX M
  have := metrizableSpace_of_t3_secondCountable M
  obtain ⟨T, hT, hTu⟩ := isOpen_iUnion_countable (fun x : M ↦ (chartAt HX x).source)
    fun x ↦ (chartAt HX x).open_source
  have : Countable T := hT.to_subtype
  refine hasCoveringDimLE_of_countable_isLocallyClosed_cover
    (A := fun x : T ↦ (chartAt HX (x : M)).source)
    (fun x ↦ (chartAt HX (x : M)).open_source.isLocallyClosed) ?_ fun x ↦ ?_
  · rw [← biUnion_eq_iUnion T fun x _ ↦ (chartAt HX x).source, hTu]
    exact eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, mem_chart_source HX x⟩
  · have h1 : IsEmbedding ((chartAt HX (x : M)).source.domRestrict (chartAt HX (x : M))) :=
      (chartAt HX (x : M)).isOpenEmbedding_restrict.isEmbedding
    exact ((toEuclidean (E := EX)).toHomeomorph.isEmbedding.comp
      (IX.isClosedEmbedding.isEmbedding.comp h1)).hasCoveringDimLE
        (hasCoveringDimLE_euclideanSpace _)

variable [IX.Boundaryless]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G]
  (M : Type*) [TopologicalSpace M] [ChartedSpace HX M] [IsManifold IX ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul IG IX ∞ G M]

include IG IX in
/-- **Differentiable `G`-manifolds are `G`-ENRs** (T. tom Dieck, *Transformation Groups*, II.(8.7),
p. 158). Let `G` be a compact Lie group and `M` a smooth Hausdorff second countable manifold without
boundary, with a smooth action of `G` with finitely many orbit types. Then `M` is a `G`-ENR. -/
theorem isGENR_of_contMDiffSMul (hfin : (range (orbitTypeOf G : M → OrbitType G)).Finite) :
    IsGENR G M := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) ∞
  exact (isLocallySmooth_of_contMDiffSMul IG IX G M).isGENR
    (isFiniteDimRealLieGroup_of_lieGroup IG G) (hasCoveringDimLE_of_modelWithCorners IX M) hfin

end Smooth

end TopComb
