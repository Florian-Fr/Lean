module

public import TopComb.EquivariantHopf.CompactClassification.DegreeCondition
public import TopComb.EquivariantHopf.ManifoldClassification.CodimensionOne

/-!
# The condition (5.25) for compact Lie groups

Let a compact Lie group `G` act locally smoothly on a compact space `M` with a `G`-CW structure and
orthogonally on `V`. Let `H` be a closed subgroup with finite Weyl group, and let `M^H` be a closed
connected oriented manifold of the dimension of `S^H`, with orientations which are concordant with
the action of `N(H)`.

* `TopComb.OrbitDegree.lieTopDegreeCondition_of_codimensionOne`: the condition (5.25') of Remark 5.6
  of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (1996,
  p. 107), implies the condition (5.25);
* `TopComb.OrbitDegree.lieTopDegreeCondition_of_isNilpotent`: the condition (5.25) holds for
  nilpotent groups, in particular for abelian groups.

For finite groups see `TopComb.OrbitDegree.topDegreeCondition_of_codimensionOne`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)] [ContinuousSMul G (sphere (0 : V) 1)]
  {H : Subgroup G}
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅)

include hρ

/-- **The condition (5.25) from the condition (5.25')** (Kushkuley and Balanov, Remark 5.6, p. 107)
for a compact Lie group `G` and maps to the unit sphere of `V`. Let `M^H` be a closed connected
oriented manifold of the dimension of `S^H`, with orientations which are concordant with the action
of `N(H)`. If `H` satisfies the condition (5.25'), then it satisfies the condition (5.25). -/
theorem lieTopDegreeCondition_of_codimensionOne (hM : IsLocallySmooth G M) (r : FixedRow ρ M H)
    (hr : r.NormalizerConcordant) (hcod : CodimensionOneCondition M H) :
    LieTopDegreeCondition ρ hG K H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG
  intro hHc hW q hq hdim o
  obtain rfl : q = r.m := by
    have := r.fact.out
    omega
  have := r.connectedSpace
  let c := fixedPointsEquivFixedSubMulAction M H
  let _ : ChartedSpace r.E (fixedPoints H M) :=
    chartedSpaceOfIsOpenEmbedding (U := fun _ : Unit => fixedSubMulAction H M)
      (φ := fun _ => c.symm) (fun _ => c.symm.isOpenEmbedding) fun x => ⟨(), c x, rfl⟩
  have : CompactSpace (fixedPoints H M) := compactSpace_fixedPoints_of_subgroup H
  have : ConnectedSpace (fixedPoints H M) := c.symm.surjective.connectedSpace c.symm.continuous
  have : LocallyPathConnectedSpace (fixedPoints H M) :=
    ChartedSpace.locallyPathConnectedSpace r.E _
  have : PathConnectedSpace (fixedPoints H M) := pathConnectedSpace_iff_connectedSpace.mpr ‹_›
  have : SecondCountableTopology (fixedPoints H M) :=
    ChartedSpace.secondCountable_of_sigmaCompact r.E _
  let OX : HomologicalOrientation (fixedPoints H M) r.E (r.m + 1) := r.o.comap c.isOpenEmbedding
  have := discreteTopology_normalizerQuotient hHc
  have := Fintype.ofFinite (NormalizerQuotient H)
  have hne := nonempty_fixedPoints_sphere hρ (hq.ge.trans' (Nat.succ_pos _))
  -- the translations do not depend on the topology of `G`
  have htr (w : NormalizerQuotient H) (v : integralCohomology (fixedPoints H M) (r.m + 1)) :
      integralPullback (translation (fixedPoints H M) w) (r.m + 1) v =
        ((orientationSign (G := NormalizerQuotient H) o w : ℤˣ) : ℤ) • v := by
    have i₁ : ContinuousConstSMul G M := inferInstance
    have i₂ : ContinuousConstSMul G (sphere (0 : V) 1) := inferInstance
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    have : ContinuousSMul G M := ⟨continuous_prod_of_discrete_left.mpr i₁.continuous_const_smul⟩
    have : ContinuousSMul G (sphere (0 : V) 1) :=
      ⟨continuous_prod_of_discrete_left.mpr i₂.continuous_const_smul⟩
    exact r.integralPullback_translation hρ o hr w v
  refine (closedOrbitComplex K hHc).absoluteForgetClass_injective_of_transitive
    (univ_subset_closedOrbitComplex K hHc hdim) (cyclicTarget_fixedPoints_sphere hρ hq) o
    (CellExtensionAssumptions.stabilizer_closedOrbitComplex H) OX r.finrank_eq
    (hM.isClosed_fixedAbove hHc) (hM.isENR_fixedAbove hHc (isENR_of_chartedSpace r.E _))
    (fun w x => integralPullback_pointCohomologyClass OX r.finrank_eq (htr w) x (w • x))
    fun x hx y hy hxy => ?_
  refine hM.exists_joinedIn_fixedAbove hG hHc (fun z hz d h1 h2 => ?_) hx hy hxy
  by_contra hcon
  push Not at hcon
  refine hcod z hz d h1 h2 (le_antisymm (fun g hg => hcon g hg.1 hg.2) (le_inf ?_ ?_))
  · exact Subgroup.le_normalizer
  · exact le_stabilizer_of_mem_fixedPoints z

/-- **The condition (5.25) for nilpotent groups** (Kushkuley and Balanov, Remark 5.6, p. 107, and
p. 110) for a compact Lie group, in particular for compact abelian Lie groups. -/
theorem lieTopDegreeCondition_of_isNilpotent [Group.IsNilpotent G] (hM : IsLocallySmooth G M)
    (r : FixedRow ρ M H) (hr : r.NormalizerConcordant) : LieTopDegreeCondition ρ hG K H :=
  lieTopDegreeCondition_of_codimensionOne hG hρ K hM r hr (CodimensionOneCondition.of_isNilpotent H)

end TopComb.OrbitDegree
