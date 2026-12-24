module

public import TopComb.BurnsideRing.TornehaveUnits.FiniteLieGroups
public import TopComb.GCW.Lefschetz.RepresentationSphereClass

/-!
# Chapter IV, Section 2: units of the Burnside ring of a 2-group

T. tom Dieck, *Transformation Groups*, IV (2.11), p. 243. The book states the theorem without proof
and refers to Tornehave [1984].

* `unitHom G` is the homomorphism `ν : R(G; ℝ) → A(G)*`, `[V] ↦ e(V) = 1 - [S(V)]`, of (2.10); see
  `display_IV_2_10`. `R(G; ℝ) = repRing ℝ G` is the Grothendieck ring of the finite-dimensional real
  representations of `G`.
* `[S(V)]` is the element `representationSphereClass ρ` of `A(G)`; for an orthogonal representation
  `V` it is the only element with the marks `χ(S(V)^H)`; see `display_IV_2_10_marks`.
* For a finite group which is considered as a compact Lie group, `ν` is
  `LieBurnsideRing.unitHom G`; see `display_IV_2_10_ring_lie`.
-/

@[expose] public section

open Module TopComb TopComb.BurnsideRing TauCeti

namespace TomDieck

universe u

/-- **IV(2.11), Theorem** (Tornehave). Let `G` be a finite 2-group. Then the homomorphism
`ν : R(G; ℝ) → A(G)*` of (2.10), `V ↦ e(V)`, is surjective. -/
theorem theorem_IV_2_11 {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    Function.Surjective (unitHom G) :=
  unitHom_surjective_of_isPGroup hG

/-- **IV(2.11)** in terms of representations: for each unit `u` of the Burnside ring `A(G)` of a
finite 2-group there is an orthogonal representation `V = ℝᵐ` of `G` with `u = e(V) = 1 - [S(V)]`,
that is `φ_H(u) = 1 - χ(S(V)^H) = (-1)^(dim V^H)` for all subgroups `H`. -/
theorem theorem_IV_2_11_representations {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (u : (BurnsideRing G)ˣ) :
    ∃ (m : ℕ) (ρ : Representation ℝ G (EuclideanSpace ℝ (Fin m))) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖),
      (u : BurnsideRing G) = 1 - representationSphereClass ρ ∧
      ∀ H : Subgroup G,
        (letI := unitSphereAction ρ hρ
         haveI := finiteCWType_fixed_unitSphere ρ hρ H
         mark H u = 1 - eulerChar
           (fixedSubMulAction H (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))) ∧
        mark H u = (-1) ^ finrank ℝ (repFixedSpace ρ H) := by
  obtain ⟨V, hV⟩ := exists_eq_representationUnits_of_isPGroup hG u
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨m, ρ, e, hρ, -, he⟩ := exists_orthogonal_representation V.ρ
    fun f v => continuous_of_discreteTopology
  have hu : (u : BurnsideRing G) = representationUnit ρ := by
    rw [hV, coe_representationUnits]
    exact representationUnit_congr _ _ (finrank_repFixedSpace_of_equiv e he)
  refine ⟨m, ρ, hρ, hu.trans (representationUnit_eq_one_sub ρ), fun H => ⟨?_, ?_⟩⟩
  · rw [hu, representationUnit_eq_one_sub, map_sub, map_one, mark_representationSphereClass ρ hρ]
  · rw [hu, mark_representationUnit]

section Lie

attribute [local instance] finiteFixedOrbits_of_fact

/-- **IV(2.11)** for a finite 2-group `G` which is considered as a compact Lie group, with the ring
`A(G)` of the classes of finite `G`-complexes and the ring of continuous real representations. -/
theorem theorem_IV_2_11_lie {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [Finite G]
    (hG : IsPGroup 2 G) : Function.Surjective (LieBurnsideRing.unitHom G) :=
  LieBurnsideRing.unitHom_surjective_of_isPGroup hG

end Lie

end TomDieck
