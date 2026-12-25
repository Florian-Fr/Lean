module

public import TopComb.CompactLie.MaximalRankEuler
import TopComb.CompactLie.LieBridge

/-!
# Chapter 3, §3. Euler characteristics of homogeneous spaces of maximal rank

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Lemma 3.9 (p. 72). Let `K` be a closed subgroup of maximal rank of a compact Lie group `G`, and let
`T` be a maximal torus of `G` that lies in `K`. The Euler characteristic of `G/K` is the number
`|N(T, K)|` of the cosets of `N(T) ∩ K` in the normalizer `N(T)`. This number is the relative index
`K.relIndex (Subgroup.normalizer T)`.

* `lemma_3_9`: the formula for each maximal torus `T ≤ K`;
* `lemma_3_9_of_lieRank_eq`: the formula from the equality of the ranks of `K` and `G`;
* `lemma_3_9_cech`: the formula for the Euler characteristic in Čech cohomology.

The left action of `T` on `G/K` has the fixed point set `N(T, K)`, which is finite, and the Euler
characteristic of a compact space with an action of a torus is that of the fixed point set.
-/

@[expose] public section

open Set TauCeti TauCeti.Lie TopComb
open scoped ContDiff Manifold

namespace KushkuleyBalanov

/-- **Lemma 3.9** (p. 72) for the alternating sum of the ranks of the integral Čech cohomology
groups. For a closed subgroup `K` that contains the maximal torus `T` of `G`, the Euler
characteristic of `G/K` is the number of the cosets of `N(T) ∩ K` in `N(T)`. -/
theorem lemma_3_9_cech {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {T K : Subgroup G} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hT : IsMaximalTorus T) (hK : IsClosed (K : Set G)) (ht : T ≤ K) :
    Cech.eulerChar (G ⧸ K) ∅ = K.relIndex (Subgroup.normalizer (T : Set G)) := by
  have : T2Space G := hG.1
  exact eulerChar_quotient_eq_relIndex hG hT hK ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {T K : Subgroup G}

include I

/-- **Lemma 3.9** (p. 72). Let `K` be a closed subgroup of maximal rank of a compact Lie group `G`,
that is, `K` contains a maximal torus `T` of `G`. Then `χ(G/K) = |N(T, K)|`, the number of the
cosets of `N(T) ∩ K` in the normalizer `N(T)`. -/
theorem lemma_3_9 (hT : IsMaximalTorus T) (hK : IsClosed (K : Set G)) (ht : T ≤ K) :
    haveI := TopComb.finiteCWType_quotient I hK
    eulerChar (G ⧸ K) = K.relIndex (Subgroup.normalizer (T : Set G)) :=
  eulerChar_quotient_eq_relIndex_normalizer I hT hK ht

/-- **Lemma 3.9** (p. 72) from the equality of the ranks. If a closed subgroup `K` of a compact Lie
group `G` has the same rank as `G`, then `K` contains a maximal torus `T` of `G`, and
`χ(G/K) = |N(T, K)|` for each such `T`. -/
theorem lemma_3_9_of_lieRank_eq (hK : IsClosed (K : Set G))
    (hr : lieRank K = lieRank (⊤ : Subgroup G)) :
    haveI := TopComb.finiteCWType_quotient I hK
    (∃ T : Subgroup G, IsMaximalTorus T ∧ T ≤ K) ∧
      ∀ T : Subgroup G, IsMaximalTorus T → T ≤ K →
        eulerChar (G ⧸ K) = K.relIndex (Subgroup.normalizer (T : Set G)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  exact ⟨exists_isMaximalTorus_le_of_lieRank_eq (isFiniteDimRealLieGroup_of_lieGroup I G) hr,
    fun _ hT ht => lemma_3_9 I hT hK ht⟩

end KushkuleyBalanov
