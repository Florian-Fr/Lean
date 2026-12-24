module

public import TopComb.BurnsideRingLie.Marks

/-!
# Chapter IV, Section 3: Euler characteristics of fixed point sets

T. tom Dieck, *Transformation Groups*, IV (3.5), p. 250. The space `ψ(G)` of the conjugacy classes
of closed subgroups is `TopComb.SubgroupClassSpace G`, and `χ(X^H)` is `TopComb.fixedEulerChar H X`.
The Euler characteristic is defined by the ranks of the integral Čech cohomology groups; for a
Euclidean neighbourhood retract they agree with the singular ones
(`TomDieck.eulerChar_eq_singular`).
-/

@[expose] public section

open TopComb

namespace TomDieck

universe u

/-- **Proposition IV(3.5)**: let `X` be a compact `G`-ENR for a compact Lie group `G`. Then the map
`ψ(G) → ℤ`, `(H) ↦ χ(X^H)`, is well defined and continuous, where `ℤ` has the discrete topology. -/
theorem proposition_IV_3_5 {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X : CompactGENR G) :
    ∃ f : SubgroupClassSpace G → ℤ, Continuous f ∧
      ∀ H : SubgroupSpace G, f (.mk H) = fixedEulerChar H.toSubgroup X :=
  have := X.isGENR.continuousSMul
  ⟨classEulerChar (G := G) X, (X.isGENR.isLocallyConstant_fixedEulerChar hG).continuous,
    fun _ => rfl⟩

end TomDieck
