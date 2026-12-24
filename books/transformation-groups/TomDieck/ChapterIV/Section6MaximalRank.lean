module

public import TopComb.TransformationGroups.LieRank
import TopComb.CompactLie.LieBridge
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank

/-!
# Chapter IV, Section 6: connected subgroups of maximal rank

T. tom Dieck, *Transformation Groups*, IV.(6.6), p. 263, a theorem of A. Borel and J. de Siebenthal.

The rank of a closed subgroup `K` of a compact Lie group is `TopComb.lieRank K`, the dimension of a
maximal torus of `K`; the rank of `G` is `lieRank ⊤`. Subgroups are closed, as in the book. The
group `G` need not be connected.

The book refers to the literature for the proof. The proof here derives the theorem from (6.2) and
(6.10): a closed connected subgroup `K` of maximal rank has finite index in its normalizer, so it is
the identity component of its normalizer, and only finitely many conjugacy classes of normalizers of
connected subgroups occur.
-/

@[expose] public section

open Manifold TopComb
open scoped ContDiff

namespace TomDieck

/-- **Theorem IV.(6.6)** (p. 263, Borel–de Siebenthal). A compact Lie group `G` has only a finite
number of conjugacy classes of (closed) connected subgroups of maximal rank, that is, with
`rank K = rank G`. Connectedness of `G` is not needed. -/
theorem theorem_IV_6_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] :
    {o : OrbitType G | ∃ K : Subgroup G, IsClosed (K : Set G) ∧ IsConnected (K : Set G) ∧
      lieRank K = lieRank (⊤ : Subgroup G) ∧ o = OrbitType.mk K}.Finite := by
  refine (finite_orbitType_maximalRank (isFiniteDimRealLieGroup_of_lieGroup I G)).subset ?_
  rintro _ ⟨K, hK, hKc, hr, rfl⟩
  exact ⟨K, ⟨hK, hKc, hr⟩, rfl⟩

/-- **Theorem IV.(6.6)**, proof. A closed subgroup `K` of maximal rank of a compact Lie group has
finite index in its normalizer. -/
theorem theorem_IV_6_6_normalizer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] (K : Subgroup G) (hK : IsClosed (K : Set G))
    (hr : lieRank K = lieRank (⊤ : Subgroup G)) :
    Finite (Subgroup.normalizer (K : Set G) ⧸
      K.subgroupOf (Subgroup.normalizer (K : Set G))) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨T, hT, hTK⟩ := exists_isMaximalTorus_le_of_lieRank_eq hG hr
  exact Nat.finite_of_card_ne_zero (relIndex_normalizer_ne_zero_of_isMaximalTorus_le hG hT hK hTK)

end TomDieck
