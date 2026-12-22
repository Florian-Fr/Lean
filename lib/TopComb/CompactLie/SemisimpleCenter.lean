module

public import TopComb.CompactLie.SemisimpleCoverLie
public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# Semisimple compact Lie groups have finite centre

Bredon, *Introduction to Compact Transformation Groups*, p. 30, calls a compact connected Lie group
semisimple when the identity component `T₀` of its centre is trivial. For a compact Lie group this
holds exactly when the centre is finite (`TopComb.SemisimpleCover.finite_center_iff`): the centre is
a closed subgroup, hence a compact Lie group, whose identity component is open.

* `TopComb.SemisimpleCover.finite_center_iff`: the centre is finite if and only if its identity
  component is `{1}`.
* `TopComb.SemisimpleCover.compactSpace_universalCover_of_connectedComponentIn_center`:
  Theorem 0.6.10 with the book's hypothesis `T₀ = {1}`.
-/

@[expose] public section

open Set Topology TauCeti

open scoped ContDiff Manifold

namespace TopComb.SemisimpleCover

/-- **The centre is closed**: the centre of a Hausdorff topological group is closed. -/
theorem isClosed_center {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] : IsClosed (Subgroup.center G : Set G) := by
  have : (Subgroup.center G : Set G) = ⋂ g : G, {z | g * z = z * g} := by
    ext z
    simp [Subgroup.mem_center_iff]
  rw [this]
  exact isClosed_iInter fun g ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- **Semisimple means finite centre.** The centre of a compact Lie group `G` is finite if and
only if its identity component `T₀` is `{1}` (Bredon, *Introduction to Compact Transformation
Groups*, p. 30). -/
theorem finite_center_iff {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Finite (Subgroup.center G) ↔ connectedComponentIn (Subgroup.center G : Set G) 1 = {1} := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hcl : IsClosed (Subgroup.center G : Set G) := isClosed_center
  have hZ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hcl
  have hc := connectedComponentIn_eq_image (F := (Subgroup.center G : Set G)) (x := 1)
    (Subgroup.one_mem _)
  constructor
  · intro hfin
    rw [hc, totallyDisconnectedSpace_iff_connectedComponent_singleton.1 inferInstance,
      image_singleton]
  · intro h
    obtain ⟨-, d, cs, -⟩ := hZ
    let _ := cs
    have : LocallyConnectedSpace (Subgroup.center G) :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) _
    have h1 : connectedComponent (1 : Subgroup.center G) = {1} := by
      apply Subtype.val_injective.image_injective
      exact (hc.symm.trans h).trans (by rw [image_singleton]; rfl)
    have hopen : IsOpen ({1} : Set (Subgroup.center G)) := h1 ▸ isOpen_connectedComponent
    have := discreteTopology_of_isOpen_singleton_one hopen
    have : CompactSpace (Subgroup.center G) := isCompact_iff_compactSpace.mp hcl.isCompact
    exact finite_of_compact_of_discrete

/-- **Weyl's theorem** (Bredon, *Introduction to Compact Transformation Groups*, Theorem 0.6.10,
p. 30), with the book's definition of semisimplicity: if `G` is a compact connected Lie group
and the identity component `T₀` of its centre is `{1}`, the universal covering group of `G` is
compact. -/
theorem compactSpace_universalCover_of_connectedComponentIn_center {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G]
    (h : connectedComponentIn (Subgroup.center G : Set G) 1 = {1}) :
    CompactSpace (UniversalCover (1 : G)) := by
  have := (finite_center_iff (isFiniteDimRealLieGroup_of_lieGroup I G)).2 h
  exact compactSpace_universalCover_of_finite_center I

end TopComb.SemisimpleCover
