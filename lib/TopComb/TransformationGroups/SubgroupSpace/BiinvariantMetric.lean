module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Bi-invariant metrics on compact groups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise IV.(3.8) 1 (p. 251): a compact
Lie group has a metric `d` with `d(g x, g y) = d(x, y) = d(x g, y g)` that defines its topology.
This holds for every compact metrizable group: `x ↦ ((a, b) ↦ a x b)` embeds `G` in the space of
continuous maps `G × G → G` with the supremum metric, that is,
`d(x, y) = sup {d₀(a x b, a y b) | a, b ∈ G}` for a given metric `d₀` on `G`.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

/-- **Bi-invariant metrics** (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 1 (p. 251)).
A compact metrizable group has a metric that defines its topology and is invariant under left and
right translations. -/
theorem exists_biinvariant_metricSpace (G : Type*) [Group G] [t : TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] :
    ∃ m : MetricSpace G, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
      (∀ g x y : G, m.dist (g * x) (g * y) = m.dist x y) ∧
      ∀ g x y : G, m.dist (x * g) (y * g) = m.dist x y := by
  let m₀ := metrizableSpaceMetric G
  let F : G → C(G × G, G) := fun x => ⟨fun p => p.1 * x * p.2, by fun_prop⟩
  have hF : Continuous F := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : G × (G × G) => q.2.1 * q.1 * q.2.2
    fun_prop
  have hinj : Function.Injective F := fun x y h => by
    simpa [F] using congrArg (fun f : C(G × G, G) => f (1, 1)) h
  have hemb : IsEmbedding F := (hF.isClosedEmbedding hinj).isEmbedding
  have hdist : ∀ (e : G × G ≃ G × G) (x y x' y' : G), (∀ p, F x' p = F x (e p)) →
      (∀ p, F y' p = F y (e p)) → dist (F x') (F y') = dist (F x) (F y) := by
    intro e x y x' y' hx hy
    rw [ContinuousMap.dist_eq_iSup, ContinuousMap.dist_eq_iSup,
      ← e.iSup_comp (g := fun p => dist (F x p) (F y p))]
    exact iSup_congr fun p => by rw [hx, hy]
  refine ⟨hemb.comapMetricSpace F, rfl, fun g x y => ?_, fun g x y => ?_⟩
  · exact hdist ((Equiv.mulRight g).prodCongr (Equiv.refl G)) x y _ _
      (fun p => by simp [F, mul_assoc]) fun p => by simp [F, mul_assoc]
  · exact hdist ((Equiv.refl G).prodCongr (Equiv.mulLeft g)) x y _ _
      (fun p => by simp [F, mul_assoc]) fun p => by simp [F, mul_assoc]

end TopComb
