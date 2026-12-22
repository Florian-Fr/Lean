module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Strong
public import TopComb.Manifold.Multijet.Refinement

/-!
# The Baire property for Whitney topologies on smooth maps

The weak Whitney topology is completely metrizable on a σ-compact source with locally
compact model space and Banach target. Halving the tolerances of a strong chart control
and imposing non-strict inequalities gives a weakly closed strong neighbourhood. This
transfers the Baire property to the strong Whitney topology even on a noncompact source.
-/

@[expose] public section

open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney Uniformity
open ContMDiffMap TopologicalSpace

namespace TopComb.Multijet

variable {E H X V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every strong Whitney neighbourhood contains a weakly closed strong neighbourhood. -/
theorem exists_weakClosed_strong_nhds {n : WithTop ℕ∞} [IsManifold I n X]
    (f : C^n⟮I, X; 𝓘(ℝ, V), V⟯) (U : Set C^n⟮I, X; 𝓘(ℝ, V), V⟯)
    (hU : U ∈ @nhds _ manifoldStrongWhitneyTopology f) :
    ∃ B ⊆ U, B ∈ @nhds _ manifoldStrongWhitneyTopology f ∧ IsClosed B := by
  obtain ⟨c, hc⟩ := mem_nhds_manifoldStrongWhitney_iff.mp hU
  let d : StrongCkControl I X n := { c with
    tolerance := fun i ↦ c.tolerance i / 2
    tolerance_pos := fun i ↦ half_pos (c.tolerance_pos i) }
  let B := ⋂ i, {g : C^n⟮I, X; 𝓘(ℝ, V), V⟯ |
    chartCkSeminorm (c.center i) (c.compact i) c.order c.order_le (g - f) ≤ c.tolerance i / 2}
  refine ⟨B, ?_, mem_nhds_manifoldStrongWhitney_iff.mpr ⟨d, ?_⟩, ?_⟩
  · exact fun _ hg ↦ hc (StrongCkControl.mem_ball.mpr fun i ↦
      lt_of_le_of_lt (Set.mem_iInter.mp hg i) (half_lt_self (c.tolerance_pos i)))
  · exact fun _ hg ↦ Set.mem_iInter.mpr fun i ↦ (StrongCkControl.mem_ball.mp hg i).le
  · refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    exact (continuous_chartCkSeminorm (c.center i) (c.compact i) c.order c.order_le).comp
      (continuous_id.sub continuous_const)

variable [IsManifold I ∞ X] [LocallyCompactSpace E] [SigmaCompactSpace X] [CompleteSpace V]

/-- Complete metrizability of the weak Whitney topology for a σ-compact source. -/
theorem completelyMetrizable_smoothMaps_weak :
    IsCompletelyMetrizableSpace C^∞⟮I, X; 𝓘(ℝ, V), V⟯ := by
  let S := C^∞⟮I, X; 𝓘(ℝ, V), V⟯
  let _ : MetrizableSpace S := metrizableSpace_manifoldWeakWhitney_of_sigmaCompact
  let _ : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  let _ : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  let _ : (𝓤 S).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : CompleteSpace S := completeSpace_manifoldWeakWhitney
  infer_instance

/-- Baire property of the weak Whitney topology for a σ-compact source. -/
theorem baireSpace_smoothMaps_weak : BaireSpace C^∞⟮I, X; 𝓘(ℝ, V), V⟯ := by
  have := completelyMetrizable_smoothMaps_weak (I := I) (X := X) (V := V)
  infer_instance

/-- Baire property of the strong Whitney topology for a σ-compact source. -/
theorem baireSpace_smoothMaps_strong :
    @BaireSpace C^∞⟮I, X; 𝓘(ℝ, V), V⟯ manifoldStrongWhitneyTopology := by
  have := completelyMetrizable_smoothMaps_weak (I := I) (X := X) (V := V)
  exact baireSpace_of_refinement (S := C^∞⟮I, X; 𝓘(ℝ, V), V⟯)
    (t := manifoldWeakWhitneyTopology) manifoldStrongWhitneyTopology
    manifoldStrongWhitneyTopology_le_manifoldWeakWhitneyTopology
    exists_weakClosed_strong_nhds

end TopComb.Multijet
