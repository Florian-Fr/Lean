module

public import TopComb.Index.OrbitDegreeCompact.FiniteWeylGroup
public import TopComb.Index.OrbitDegreeCorollaries.TargetManifold
public import TopComb.TransformationGroups.LinearOrbitSpace

/-!
# The representation of a chart at a fixed point for compact Lie groups

Let a compact Lie group `G` act on a manifold `N` by a locally smooth action, let `y` be a point
which is fixed by `G`, and let `T` be the representation of a linear chart at `y`. For the
comparison of the equivariant maps to `N` and to the unit sphere of `ℝ ⊕ T` by the equivariant
collapse `N → S(ℝ ⊕ T)`, this module provides the continuity of the action on `ℝ ⊕ T` and the
dimensions of the fixed sets of the closed subgroups. For finite groups the dimensions are computed
in `TopComb.OrbitDegree.coveringDim_fixedSphere_collapseRep`.

* `TopComb.OrbitDegreeMaximalRank.continuous_collapseRep`: the continuity;
* `TopComb.OrbitDegreeMaximalRank.coveringDim_fixed_eq_finrank`: the dimension of a connected fixed
  set;
* `TopComb.OrbitDegreeMaximalRank.coveringDim_fixedSphere_collapseRep_of_isClosed`: the equality of
  the dimensions of `N^K` and `S(ℝ ⊕ T)^K`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact

/-- A connected metrizable space whose points are locally Euclidean has the dimension of any of its
points. -/
theorem coveringDim_eq_of_isLocallyEuclideanAt {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [PreconnectedSpace X] (h : ∀ x : X, ∃ m, IsLocallyEuclideanAt x m) {x : X} {n : ℕ}
    (hx : IsLocallyEuclideanAt x n) : coveringDim X = n := by
  have hc : IsClopen {z : X | IsLocallyEuclideanAt z n} := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hz => ?_),
      isOpen_setOf_isLocallyEuclideanAt n⟩
    obtain ⟨m, hm⟩ := h z
    filter_upwards [(isOpen_setOf_isLocallyEuclideanAt m).mem_nhds hm] with w hw hn
    exact hz (IsLocallyEuclideanAt.eq hw hn ▸ hm)
  have hu := hc.eq_univ ⟨x, hx⟩
  have : Nonempty X := ⟨x⟩
  exact coveringDim_eq_of_forall_isLocallyEuclideanAt fun z => hu.ge (mem_univ z)

variable {G : Type*} [Group G] {N : Type} [TopologicalSpace N] [MulAction G N]
  {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {y : N}

/-- **Continuity of the representation of the chart.** The action of `G` on `ℝ ⊕ T` is continuous if
the action on `N` is continuous. -/
theorem continuous_collapseRep [TopologicalSpace G] [ContinuousSMul G N]
    (τ : LinearTube N T (⊤ : Subgroup G) y) :
    Continuous fun p : G × WithLp 2 (ℝ × T) => τ.collapseRep p.1 p.2 := by
  have h : Continuous fun p : G × T => τ.fullRep p.1 p.2 := by
    rw [τ.isOpenEmbedding.isInducing.continuous_iff]
    refine (continuous_fst.smul (τ.e.continuous.comp continuous_snd)).congr fun p => ?_
    exact (τ.apply_fullRep p.1 p.2).symm
  have hp := WithLp.prod_continuous_ofLp 2 ℝ T
  refine (WithLp.prod_continuous_toLp 2 ℝ T).comp (Continuous.prodMk ?_ ?_)
  · exact continuous_fst.comp (hp.comp continuous_snd)
  · exact h.comp (continuous_fst.prodMk (continuous_snd.comp (hp.comp continuous_snd)))

variable [TopologicalSpace G] [CompactSpace G] [T2Space N] [CompactSpace N] [ContinuousSMul G N]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hN : IsLocallySmooth G N) {K : Subgroup G}
  (hK : IsClosed (K : Set G)) (hc : IsPreconnected (fixedSubMulAction K N : Set N))

include hG hN hK hc

/-- **The dimension of a connected fixed set** of a closed subgroup of a compact Lie group. -/
theorem coveringDim_fixed_eq_finrank [FiniteDimensional ℝ T] (τ : LinearTube N T K y) :
    coveringDim (fixedSubMulAction K N) = finrank ℝ τ.fix := by
  have : MetrizableSpace N := metrizableSpace_of_isLocallySmooth hG hN
  have : MetrizableSpace (fixedSubMulAction K N) :=
    (IsEmbedding.subtypeVal (p := (· ∈ fixedSubMulAction K N))).metrizableSpace
  have : PreconnectedSpace (fixedSubMulAction K N) := isPreconnected_iff_preconnectedSpace.mp hc
  refine coveringDim_eq_of_isLocallyEuclideanAt (fun x => ?_) τ.isLocallyEuclideanAt
  obtain ⟨S, _, _, _, ⟨χ⟩⟩ := exists_linearTube_of_mem hG hN hK x.2
  exact ⟨_, χ.isLocallyEuclideanAt⟩

/-- **The dimensions of the fixed sets.** If the fixed set `N^K` of the closed subgroup `K` is
connected, it has the dimension of the `K`-fixed points in the unit sphere of `ℝ ⊕ T`. -/
theorem coveringDim_fixedSphere_collapseRep_of_isClosed [FiniteDimensional ℝ T]
    (τ : LinearTube N T (⊤ : Subgroup G) y) :
    letI := sphereAction τ.collapseRep
    coveringDim (fixedSubMulAction K (sphere (0 : WithLp 2 (ℝ × T)) 1)) =
      coveringDim (fixedSubMulAction K N) := by
  let _ := sphereAction τ.collapseRep
  rw [coveringDim_fixed_eq_finrank hG hN hK hc (τ.restrict (le_top : K ≤ ⊤)), ← τ.fixedVec_fullRep]
  exact coveringDim_fixedSphere (ρ := τ.collapseRep) (fun _ _ => rfl)
    (finrank_fixedVec_suspensionRep _ _)

end TopComb.OrbitDegreeMaximalRank
