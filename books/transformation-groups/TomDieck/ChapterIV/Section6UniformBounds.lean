module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Basic
import TopComb.LieGroups.SubgroupLimits.UniformWeylBound

/-!
# Chapter IV, Section 6: the bound for the set `F(G)` depends only on `|G/G₀|` and `dim G`

T. tom Dieck, *Transformation Groups*, proof of IV.(6.9), p. 265.

For a compact Lie group `G` let `F(G)` be the set of the orders `|WH|` for the closed subgroups `H`
of `G` with `WH = NH/H` finite. The book proves by induction that `F(G)` has an upper bound
`a = a(G/G₀, dim G)`. The induction step uses the finiteness theorem (6.5), which rests on the
classification of compact Lie groups.

The proof here does not use (6.5). As in the book, `H` is replaced by the finite subgroup `H/H₀` of
`U = N(H₀)/H₀`. The number of components of `U` is bounded in terms of `|G/G₀|` and `dim G`: the
normalizer of `H₀` is described by the adjoint representation in the orthogonal group `O(dim G)`,
and `O(d)` has only finitely many conjugacy classes of closed connected semisimple subgroups.
-/

@[expose] public section

open Manifold Module TopComb
open scoped ContDiff

namespace TomDieck

/-- **Theorem IV.(6.9)**, the bound for `F(G)` (p. 265). For all numbers `k` and `d` there is a
number `a` such that for every compact Lie group `G` with `|G/G₀| ≤ k` and `dim G ≤ d` and every
closed subgroup `H` of `G` with `WH` finite, `|WH| ≤ a`. -/
theorem theorem_IV_6_9_bddAbove_uniform (k d : ℕ) :
    ∃ a : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G] [IsTopologicalGroup G],
      (Subgroup.connectedComponentOfOne G).index ≤ k → finrank ℝ E ≤ d →
        ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (Subgroup.normalizer (H : Set G) ⧸
          H.subgroupOf (Subgroup.normalizer (H : Set G))) →
            Nat.card (Subgroup.normalizer (H : Set G) ⧸
              H.subgroupOf (Subgroup.normalizer (H : Set G))) ≤ a := by
  obtain ⟨a, ha⟩ := exists_forall_relIndex_normalizer_le_of_isClosed_uniform d k
  refine ⟨a, ?_⟩
  intro E _ _ _ MG _ I G _ _ _ _ _ _ hk hd H hH hW
  exact ha I G hd hk H hH (Subgroup.index_ne_zero_of_finite
    (H := H.subgroupOf (Subgroup.normalizer (H : Set G))))

end TomDieck
