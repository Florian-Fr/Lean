module

public import TopComb.BurnsideRing.RitterSegal.Surjectivity
public import TopComb.BurnsideRingLie.Characters.EulerIsomorphism

/-!
# The equivariant Euler characteristic when the component group is a `p`-group

Let `G` be a compact Lie group whose component group `G/G₀` is a `p`-group. By the theorem of Ritter
and Segal for `G/G₀`, the equivariant Euler characteristic `χ_G : A(G) → R(G/G₀; ℚ)`,
`[X] ↦ ∑ (-1)ⁱ [Hᵢ(X; ℚ)]`, is surjective
(`LieBurnsideRing.surjective_componentEulerCharacter_rat_of_isPGroup`).
-/

@[expose] public section

noncomputable section

namespace TopComb

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact locallyPathConnectedSpace_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **`χ_G : A(G) → R(G/G₀; ℚ)` is surjective** if the component group `G/G₀` is a `p`-group. -/
theorem surjective_componentEulerCharacter_rat_of_isPGroup {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p (G ⧸ Subgroup.connectedComponentOfOne G)) :
    Function.Surjective (componentEulerCharacter ℚ G) := fun y => by
  have := finite_quotient_connectedComponentOfOne (G := G)
  obtain ⟨z, rfl⟩ := BurnsideRing.linearization_rat_surjective_of_isPGroup hp y
  exact linearization_mem_range ℚ z

end LieBurnsideRing

end TopComb
