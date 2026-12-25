module

public import TopComb.EquivariantRetracts.SmoothManifolds
public import TauCeti.Geometry.Manifold.LocallyContractible
public import TauCeti.Topology.Algebra.Module.LocallyContractible

@[expose] public section

/-!
# Neighbourhood retractions of closed manifolds in Euclidean space

A closed subset `Z` of a space `W` of finite dimension that is a topological manifold is a Euclidean
neighbourhood retract, hence a retract of an open neighbourhood in `W`
(`TopComb.FramedManifolds.exists_retraction`). So every cohomology class of `Z` is the restriction
of a class of a neighbourhood.
-/

noncomputable section

open Set Topology Module TopologicalSpace

namespace TopComb.FramedManifolds

/-- **Closed submanifolds are neighbourhood retracts**: if the closed subset `Z` of the metrizable
space `W` with a countable basis is a topological manifold, there are an open set `E ⊇ Z` and a map
`E → Z` that is the identity on `Z`. -/
theorem exists_retraction {W G : Type*} [TopologicalSpace W] [MetrizableSpace W]
    [SecondCountableTopology W] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {Z : Set W} (hZ : IsClosed Z) [ChartedSpace G Z] {O : Set W} (hO : IsOpen O) (hZO : Z ⊆ O) :
    ∃ (E : Set W) (_ : IsOpen E) (hE : Z ⊆ E) (r : C(E, Z)), E ⊆ O ∧
      ∀ z : Z, r (inclusion hE z) = z := by
  let _ := metrizableSpaceMetric W
  have h₁ := hasCoveringDimLE_of_modelWithCorners (modelWithCornersSelf ℝ G) Z
  have h₂ : LocallyCompactSpace Z := ChartedSpace.locallyCompactSpace G Z
  have h₃ := ChartedSpace.stronglyLocallyContractibleSpace G Z
  have h : IsENR Z := isENR_iff.2 ⟨inferInstance, inferInstance, h₂, ⟨_, h₁⟩,
    StronglyLocallyContractibleSpace.locallyContractible⟩
  rcases h with h | ⟨m, e, N, r, he, hN, heN, hr, hre⟩
  · have hZe : Z = ∅ := isEmpty_coe_sort.1 h
    subst hZe
    exact ⟨∅, isOpen_empty, subset_rfl, .id _, empty_subset _, fun z => rfl⟩
  · obtain ⟨U, hU, hZU, F, hF⟩ := exists_extension_neighborhood_of_retract he.continuous hN heN
      ⟨_, hr.domRestrict⟩ hre hZ (ContinuousMap.id Z)
    exact ⟨U ∩ O, hU.inter hO, subset_inter hZU hZO,
      F.comp ⟨inclusion inter_subset_left, continuous_inclusion _⟩, inter_subset_right,
      fun z => hF z⟩

end TopComb.FramedManifolds
