module

public import TauCeti.Topology.Compactness.DeltaGeneratedSpace
public import TopComb.AdditiveInvariant.PointedClasses.DeltaProduct
public import TopComb.EquivariantRetracts.Characterization
public import TopComb.GCW.Colimit

/-!
# Delta-generated retracts and complexes

* `IsENR.deltaGeneratedSpace`: Euclidean neighbourhood retracts are delta-generated; in particular
  a compact Lie group and its orbits are delta-generated.
* `RelGCWComplex.deltaGeneratedSpace_skeletonLT`, `RelGCWComplex.deltaGeneratedSpace_univ`: the
  skeleta of a `G`-complex are delta-generated, for a compact Lie group `G`, and so is the complex.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Metric

namespace TopComb

/-- Open subsets of Euclidean spaces are delta-generated. -/
theorem deltaGeneratedSpace_of_isOpen_euclideanSpace {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) : DeltaGeneratedSpace U := by
  have hE : DeltaGeneratedSpace (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isQuotientMap.isGeneratedBy
  choose r hr hrU using fun x : U ↦ Metric.isOpen_iff.1 hU x x.2
  let q : (Σ _ : U, EuclideanSpace ℝ (Fin n)) → U := fun p ↦
    ⟨OpenPartialHomeomorph.univBall (p.1 : EuclideanSpace ℝ (Fin n)) (r p.1) p.2, hrU p.1 (by
      rw [← OpenPartialHomeomorph.univBall_target _ (hr p.1)]
      exact (OpenPartialHomeomorph.univBall _ _).map_source (by simp))⟩
  have hq : IsOpenQuotientMap q := by
    refine ⟨fun x ↦ ⟨⟨x, 0⟩, Subtype.ext (OpenPartialHomeomorph.univBall_apply_zero _ _)⟩,
      continuous_sigma fun x ↦ Continuous.subtype_mk
        (OpenPartialHomeomorph.continuous_univBall (x : EuclideanSpace ℝ (Fin n)) (r x)) _,
      isOpenMap_sigma.2 fun x ↦ ?_⟩
    have h := (OpenPartialHomeomorph.univBall (x : EuclideanSpace ℝ (Fin n))
      (r x)).isOpenEmbedding (by simp)
    exact IsOpenMap.subtype_mk h.isOpenMap _
  exact hq.isQuotientMap.isGeneratedBy

/-- **Euclidean neighbourhood retracts are delta-generated.** -/
theorem IsENR.deltaGeneratedSpace {X : Type*} [TopologicalSpace X] (h : IsENR X) :
    DeltaGeneratedSpace X := by
  rcases h with h | ⟨N, e, U, r, he, hU, heU, hr, hre⟩
  · have : DiscreteTopology X := inferInstance
    exact ⟨continuous_of_discreteTopology⟩
  · have := deltaGeneratedSpace_of_isOpen_euclideanSpace hU
    exact (IsQuotientMap.of_inverse (f := fun x ↦ (⟨e x, heU ⟨x, rfl⟩⟩ : U)) (g := U.domRestrict r)
      (he.continuous.subtype_mk _) hr.domRestrict hre).isGeneratedBy

/-- A compact Lie group is delta-generated. -/
theorem _root_.TopologicalGroup.IsFiniteDimRealLieGroup.deltaGeneratedSpace {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    DeltaGeneratedSpace G := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  exact (isGENR_of_isPretransitive (X := G) hG).isENR.deltaGeneratedSpace

namespace RelGCWComplex

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}

/-- The skeleta of a relative `G`-complex with a delta-generated base are delta-generated, for a
compact Lie group `G`. -/
theorem deltaGeneratedSpace_skeletonLT (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex G C D) [DeltaGeneratedSpace D] (n : ℕ) :
    DeltaGeneratedSpace (K.skeletonLT n) := by
  have := hG.deltaGeneratedSpace
  induction n with
  | zero => rwa [K.skeletonLT_zero]
  | succ n _ =>
    have : DeltaGeneratedSpace (CubeDisk n) :=
      TauCeti.instDeltaGeneratedSpaceClosedBall (0 : Fin n → ℝ) 1
    exact ((K.cells n).isQuotientMap_total (K.isClosed_skeletonLT n)).isGeneratedBy

/-- **Complexes are delta-generated**, for a compact Lie group `G`. -/
theorem deltaGeneratedSpace_univ (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex G (univ : Set X) D) [DeltaGeneratedSpace D] : DeltaGeneratedSpace X := by
  have := K.deltaGeneratedSpace_skeletonLT hG
  have := K.isQuotientMap_skeletonSigmaMap.isGeneratedBy (X := fun n ↦ Fin n → ℝ)
  exact (Homeomorph.Set.univ X).isQuotientMap.isGeneratedBy

end RelGCWComplex

end TopComb
