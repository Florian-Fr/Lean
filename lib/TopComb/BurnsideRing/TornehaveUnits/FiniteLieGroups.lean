module

public import TopComb.BurnsideRing.TornehaveUnits.NoPlaneUnits
public import TopComb.BurnsideRingLie.Characters.SphereUnits
public import TopComb.BurnsideRingLie.FiniteGroups

/-!
# The theorem of Tornehave for the ring `A(G)` of compact Lie groups

A finite 2-group `G` is also a compact Lie group of dimension 0. For the Burnside ring
`LieBurnsideRing G` of compact Lie groups, which is defined by finite `G`-complexes, and for the
ring of continuous real representations, the homomorphism `ν : R(G; ℝ) → A(G)*`, `V ↦ 1 - [S(V)]`,
is surjective (`LieBurnsideRing.unitHom_surjective_of_isPGroup`). This follows from the theorem for
the Burnside ring of finite `G`-sets by the isomorphism `LieBurnsideRing.finiteEquiv`.
-/

@[expose] public section

noncomputable section

open Module TauCeti

namespace TopComb.LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The theorem of Tornehave** for a finite 2-group `G`, considered as a compact Lie group: the
homomorphism `ν : R(G; ℝ) → A(G)*`, `V ↦ e(V) = 1 - [S(V)]`, is surjective. -/
theorem unitHom_surjective_of_isPGroup [Finite G] (hp : IsPGroup 2 G) :
    Function.Surjective (unitHom G) := fun u => by
  have : DiscreteTopology G := inferInstance
  let v : (BurnsideRing G)ˣ := Units.map (finiteEquiv G).symm.toMonoidHom u.toMul
  obtain ⟨V, hV⟩ := BurnsideRing.exists_eq_representationUnits_of_isPGroup hp v
  have hc : FDRep.isContinuous ℝ G V :=
    FDRep.isContinuous_iff.2 fun f w => continuous_of_discreteTopology
  refine ⟨SplitK0.of (⟨V, hc⟩ : ContFDRep ℝ G), ?_⟩
  rw [unitHom_of]
  refine Additive.toMul.injective (Units.ext (ext_mark fun H => ?_))
  have h : (u.toMul : LieBurnsideRing G) = finiteEquiv G (BurnsideRing.representationUnit V.ρ) := by
    rw [← BurnsideRing.coe_representationUnits, ← hV]
    exact ((finiteEquiv G).apply_symm_apply _).symm
  rw [h, mark_finiteEquiv, BurnsideRing.mark_representationUnit]
  exact mark_representationUnit V.ρ (FDRep.isContinuous_iff.1 hc) H

end TopComb.LieBurnsideRing
