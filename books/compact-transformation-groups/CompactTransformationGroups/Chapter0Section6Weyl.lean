module

public import TopComb.CompactLie.SemisimpleCenter

/-!
# Chapter 0, Section 6: Weyl's theorem

Theorem 0.6.10 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 30, for Mathlib's model of a Lie group: a group `G` with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`, as in
`CompactTransformationGroups/Chapter0Section6.lean`.

A compact connected Lie group is semisimple when the identity component `T₀` of its centre is
trivial (p. 30); `T₀` is `connectedComponentIn (Subgroup.center G : Set G) 1`. This holds exactly
when the centre is finite (`TopComb.SemisimpleCover.finite_center_iff`). The universal covering
group of `G` is TauCeti's `TauCeti.UniversalCover (1 : G)`, the space of homotopy classes of paths
from `1`, with its group structure and the covering homomorphism
`TauCeti.UniversalCover.projHom`.

* Theorem 0.6.10: `theorem_0_6_10`, with the book's hypothesis `T₀ = {1}`, and
  `theorem_0_6_10_finite_center`, with a finite centre.

The proof is not the one of the book (de Rham's theorem): the kernel `π₁(G)` of the universal
covering homomorphism is a finitely generated commutative group, each homomorphism
`π₁(G) → ℤ` extends to a continuous homomorphism `G̃ → ℝ` by Haar averaging over `G`, and such an
extension would give a nontrivial continuous homomorphism `G → S¹`, which a compact connected Lie
group with finite centre does not have, since its Lie algebra has trivial centre. So `π₁(G)` is
finite and `G̃` is compact.
-/

@[expose] public section

open Manifold

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Theorem 0.6.10** (Weyl, p. 30). If `G` is a compact connected semisimple Lie group, that
is, the identity component `T₀` of the centre of `G` is trivial, then the universal covering group
of `G` is compact. -/
theorem theorem_0_6_10 {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G]
    (hG : connectedComponentIn (Subgroup.center G : Set G) 1 = {1}) :
    CompactSpace (TauCeti.UniversalCover (1 : G)) :=
  TopComb.SemisimpleCover.compactSpace_universalCover_of_connectedComponentIn_center I hG

/-- **Theorem 0.6.10** (Weyl, p. 30), for a finite centre. If `G` is a compact connected Lie group
with finite centre, then the universal covering group of `G` is compact. -/
theorem theorem_0_6_10_finite_center {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G]
    (hG : Finite (Subgroup.center G)) : CompactSpace (TauCeti.UniversalCover (1 : G)) :=
  TopComb.SemisimpleCover.compactSpace_universalCover_of_finite_center I

end CompactTransformationGroups
