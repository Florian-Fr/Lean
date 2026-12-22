module

public import TopComb.TransformationGroups.TwistedJoinBundle
public import TopComb.TransformationGroups.TwistedJoinMetric
public import TopComb.TransformationGroups.OrbitTypeSets
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Metrizability of the universal twisted bundle

For compact Lie groups `Γ` and `G`, the spaces in the join model of tom Dieck,
*Transformation Groups*, I(8.11)–(8.12) are metrizable. Each homogeneous local model
is a compact Hausdorff quotient of a second countable group by a subgroup. The disjoint
union is metrizable even when the family of models is uncountable. We pass first to the
countable Milnor join, then to the orbit space for the compact structure group.
-/

@[expose] public section

open TopologicalSpace

namespace TopComb.TwistedBundle

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [CompactSpace G]
  (α : Γ →* MulAut G) (hα : Continuous fun z : Γ × G => α z.1 z.2)
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hα hΓ hG

/-- Each graph model is compact Hausdorff and second countable, hence metrizable. -/
theorem localModel_metrizableSpace (i : LocalIndex α) :
    MetrizableSpace ((G ⋊[α] Γ) ⧸ i.t.graph) := by
  obtain ⟨-, n, cΓ, -⟩ := hΓ
  obtain ⟨-, m, cG, -⟩ := hG
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) Γ
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) G
  have := (prodHomeomorph α).secondCountableTopology
  have := isTopologicalGroup hα
  have := compactSpace (α := α)
  have : T2Space ((G ⋊[α] Γ) ⧸ i.t.graph) := i.localObject.1
  infer_instance

/-- The disjoint union of local models is metrizable. -/
theorem localFamily_metrizableSpace : MetrizableSpace (LocalFamily α) := by
  have := localModel_metrizableSpace α hα hΓ hG
  let := fun i : LocalIndex α ↦ metrizableSpaceMetric ((G ⋊[α] Γ) ⧸ i.t.graph)
  let : MetricSpace (LocalFamily α) := Metric.Sigma.metricSpace
  infer_instance

/-- The Milnor topology on the total space of the universal twisted bundle is metrizable. -/
theorem joinTotal_metrizableSpace : MetrizableSpace (JoinTotal α) := by
  have := localFamily_metrizableSpace α hα hΓ hG
  exact MilnorJoin.metrizableSpace (LocalFamily α)

/-- The classifying space is metrizable as an orbit space of a compact group. -/
theorem joinBase_metrizableSpace :
    MetrizableSpace (JoinBase α) := by
  let := leftAction α (JoinTotal α)
  have := joinTotal_metrizableSpace α hα hΓ hG
  have := continuous_join_left hα
  exact metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := JoinTotal α)

end TopComb.TwistedBundle
