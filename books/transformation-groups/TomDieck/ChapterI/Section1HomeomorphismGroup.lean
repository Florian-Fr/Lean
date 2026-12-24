module

public import TopComb.TransformationGroups.HomeomorphismGroupInversion

/-!
# Chapter I, Section 1: the homeomorphism group of a locally connected space

T. tom Dieck, *Transformation Groups*, Proposition I.(1.24), p. 8, with the remark before it.

`TopComb.CompactOpenHomeo X` is the group `Homeo(X)`, the group of the homeomorphisms `X ≃ₜ X` with
the composition as multiplication and the topology induced from the compact-open topology of
`C(X, X)`, as in (1.21) and (1.22) in `TomDieck/ChapterI/Section1.lean`.
-/

@[expose] public section

open Set Topology

namespace TomDieck

variable {X : Type*} [TopologicalSpace X]

/-- **Proposition I.(1.24)** (p. 8). Let `X` be a locally compact and locally connected Hausdorff
space. Then `Homeo(X)`, equipped with the compact-open topology, is a topological group. The first
part states which topology this is: the topology induced by the inclusion of `Homeo(X)` in the space
`C(X, X)`, which has the sets `{f | f(K) ⊆ U}`, `K` compact and `U` open, as a subbasis. -/
theorem proposition_I_1_24 [LocallyCompactSpace X] [LocallyConnectedSpace X] [T2Space X] :
    (IsInducing (TopComb.CompactOpenHomeo.toContinuousMap :
        TopComb.CompactOpenHomeo X → C(X, X)) ∧
      (inferInstance : TopologicalSpace (TopComb.CompactOpenHomeo X)) =
        TopologicalSpace.generateFrom {S | ∃ K : Set X, IsCompact K ∧ ∃ U : Set X, IsOpen U ∧
          S = {f : TopComb.CompactOpenHomeo X | MapsTo f.toHomeomorph K U}}) ∧
    IsTopologicalGroup (TopComb.CompactOpenHomeo X) :=
  ⟨⟨TopComb.CompactOpenHomeo.isInducing_toContinuousMap,
    TopComb.CompactOpenHomeo.topology_eq_generateFrom⟩, inferInstance⟩

/-- **Proposition I.(1.24) with (1.21)** (pp. 7–8). For a locally compact and locally connected
Hausdorff space `X`, the topological group `Homeo(X)` acts continuously on `X`, and for a
topological group `G` a homomorphism `φ : G → Homeo(X)` is continuous if and only if the action
`(g, x) ↦ φ(g)(x)` of `G` on `X` is continuous. -/
theorem proposition_I_1_24_action [LocallyCompactSpace X] [LocallyConnectedSpace X] [T2Space X] :
    IsTopologicalGroup (TopComb.CompactOpenHomeo X) ∧
    (∀ (f : TopComb.CompactOpenHomeo X) (x : X), f • x = f.toHomeomorph x) ∧
    ContinuousSMul (TopComb.CompactOpenHomeo X) X ∧
    ∀ {G : Type*} [Group G] [TopologicalSpace G] (φ : G →* TopComb.CompactOpenHomeo X),
      Continuous φ ↔ Continuous fun p : G × X ↦ (φ p.1).toHomeomorph p.2 :=
  ⟨inferInstance, fun _ _ ↦ rfl, inferInstance, TopComb.CompactOpenHomeo.continuous_monoidHom_iff⟩

/-- **The remark before I.(1.24)** (p. 8). There are locally compact Hausdorff spaces `X` such that
the map `Homeo(X) → Homeo(X)`, `f ↦ f⁻¹`, is not continuous. -/
theorem remark_I_1_24 : ∃ (X : Type) (_ : TopologicalSpace X), LocallyCompactSpace X ∧ T2Space X ∧
    ¬ Continuous fun f : TopComb.CompactOpenHomeo X ↦ f⁻¹ :=
  ⟨TopComb.SequenceSum, inferInstance, inferInstance, inferInstance,
    TopComb.not_continuous_inv_compactOpenHomeo⟩

end TomDieck
