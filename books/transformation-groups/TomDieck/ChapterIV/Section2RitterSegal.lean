module

public import TopComb.BurnsideRing.RitterSegal.ComponentGroups

/-!
# Chapter IV, Section 2: rational representations of `p`-groups

T. tom Dieck, *Transformation Groups*, IV (2.8) and (2.9), p. 242. The book refers to Ritter [1972],
Segal [1972] and tom Dieck [1979] for the proof of (2.9).

* `linearization ℚ G : A(G) → R(G; ℚ)` is the homomorphism `χ_G` of (2.8), which maps a finite
  `G`-set `S` to the class `permutationClass ℚ S` of the permutation representation `ℚ(S)`; see
  `display_IV_2_8`.
* `R(G; ℚ) = repRing ℚ G` is the Grothendieck ring of the finite-dimensional rational
  representations of `G`.
* For a compact Lie group `G` with identity component `G₀`, the homomorphism
  `χ_G : A(G) → R(G/G₀; ℚ)` is `LieBurnsideRing.componentEulerCharacter ℚ G`; see
  `remark_IV_2_7_ring_lie`.
-/

@[expose] public section

open TopComb TopComb.BurnsideRing TauCeti

namespace TomDieck

universe u

variable {p : ℕ} [Fact p.Prime]

/-- **IV(2.9), Proposition** (Ritter, Segal). Let `G` be a finite `p`-group. Then the homomorphism
`χ_G : A(G) → R(G; ℚ)` of (2.8), `[S] ↦ ℚ(S)`, is surjective. -/
theorem proposition_IV_2_9 {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) :
    Function.Surjective (linearization ℚ G) :=
  linearization_rat_surjective_of_isPGroup hG

/-- **IV(2.9)** in terms of representations: for every finite-dimensional rational representation
`V` of a finite `p`-group `G` there are finite `G`-sets `S` and `T` with `V ⊕ ℚ(S) ≅ ℚ(T)`. -/
theorem proposition_IV_2_9_representations {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G)
    {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : Representation ℚ G V) :
    ∃ (S T : Type u) (_ : MulAction G S) (_ : MulAction G T) (_ : Finite S) (_ : Finite T),
      Nonempty ((ρ.prod (Representation.ofMulAction ℚ G S)).Equiv
        (Representation.ofMulAction ℚ G T)) :=
  RitterSegal.exists_equiv_permutation hG ρ

section Lie

attribute [local instance] finiteFixedOrbits_of_fact locallyPathConnectedSpace_of_fact

/-- **IV(2.9)** for the ring `A(G)` of a compact Lie group `G` whose group of components `G/G₀` is a
`p`-group, in particular for a finite `p`-group: the equivariant Euler characteristic
`χ_G : A(G) → R(G/G₀; ℚ)`, `[X] ↦ ∑ (-1)ⁱ [Hᵢ(X; ℚ)]`, is surjective. -/
theorem proposition_IV_2_9_lie {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
    (hG : IsPGroup p (G ⧸ Subgroup.connectedComponentOfOne G)) :
    Function.Surjective (LieBurnsideRing.componentEulerCharacter ℚ G) :=
  LieBurnsideRing.surjective_componentEulerCharacter_rat_of_isPGroup hG

end Lie

end TomDieck
