module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Basic
import TopComb.CompactLie.LieBridge
import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
import TopComb.LieGroups.BoundedWeylGroups.WeylGroupComponents

/-!
# Chapter IV, Section 6: the groups `WH` have boundedly many components

T. tom Dieck, *Transformation Groups*, IV.(6.9), (6.12) and (6.14), pp. 264–266.

For a closed subgroup `H` of a compact Lie group `G` let `NH` be its normalizer, `ZH` its
centralizer and `WH = NH/H`, with the quotient topology. The identity component of a topological
group `L` is `Subgroup.connectedComponentOfOne L`; a statement `|L : L₀| < b` includes that the
index is finite, which is stated as `index ≠ 0`.

The book's proof uses the finiteness theorem (6.5), which rests on the classification of compact Lie
groups, for the induction step on p. 265, and a bound for the centres of semisimple groups in terms
of the dimension for (6.14). The proofs here use neither of them:

* A finite centre `C(G)` is bounded by the order of the Weyl group: if `a` is a central element in a
  maximal torus `T`, then `a ^ |NT/T| = 1`. The order of `NT/T` is bounded in terms of `|G/G₀|` and
  `dim G` by the action of `NT` on the elements `t ∈ T` with `t³ = 1`.
* The bound for `|WH|`, for finite `H` with `WH` finite, depends only on `|G/G₀|` and `dim G`
  (`theorem_IV_6_9_finite`). So the reduction from closed to finite subgroups takes one step, for
  the groups `N(H₀)/H₀`, and no induction.
-/

@[expose] public section

open Manifold Module TopComb
open scoped ContDiff

namespace TomDieck

/-- **Theorem IV.(6.9)**, the case of finite subgroups (p. 264–265). For all numbers `k` and `d`
there is a number `a` such that for every compact Lie group `G` with `|G/G₀| ≤ k` and `dim G ≤ d`
and every finite subgroup `H` of `G` with `WH` finite, `|WH| ≤ a`. -/
theorem theorem_IV_6_9_finite (k d : ℕ) :
    ∃ a : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G] [IsTopologicalGroup G],
      (Subgroup.connectedComponentOfOne G).index ≤ k → finrank ℝ E ≤ d →
        ∀ H : Subgroup G, Finite H → Finite (Subgroup.normalizer (H : Set G) ⧸
          H.subgroupOf (Subgroup.normalizer (H : Set G))) →
            Nat.card (Subgroup.normalizer (H : Set G) ⧸
              H.subgroupOf (Subgroup.normalizer (H : Set G))) ≤ a := by
  obtain ⟨a, ha⟩ := exists_forall_relIndex_normalizer_le d k
  refine ⟨a, ?_⟩
  intro E _ _ _ MG _ I G _ _ _ _ _ _ hk hd H hH hW
  refine ha I G hd hk H hH ?_
  have hN : Finite (Subgroup.normalizer (H : Set G)) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [← Subgroup.relIndex_mul_card H, inf_eq_left.2 Subgroup.le_normalizer]
    exact mul_ne_zero (Subgroup.index_ne_zero_of_finite
      (H := H.subgroupOf (Subgroup.normalizer (H : Set G)))) Nat.card_pos.ne'
  exact Finite.of_injective _ (Subgroup.inclusion_injective (Subgroup.centralizer_le_normalizer _))

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I

/-- **Theorem IV.(6.9)**, the set `F(G)` (p. 265). For a compact Lie group `G` the set of the
numbers `|WH|`, for closed subgroups `H` with `WH` finite, has an upper bound. The bound here
depends on `G`; the book obtains one that depends only on `|G/G₀|` and `dim G`, by (6.5). -/
theorem theorem_IV_6_9_bddAbove :
    BddAbove {n : ℕ | ∃ H : Subgroup G, IsClosed (H : Set G) ∧
      Finite (Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))) ∧
      n = Nat.card (Subgroup.normalizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G)))} := by
  obtain ⟨b, hb⟩ :=
    exists_forall_relIndex_normalizer_le_of_isClosed (isFiniteDimRealLieGroup_of_lieGroup I G)
  refine ⟨b, ?_⟩
  rintro _ ⟨H, hH, hW, rfl⟩
  exact hb H hH (Subgroup.index_ne_zero_of_finite
    (H := H.subgroupOf (Subgroup.normalizer (H : Set G))))

/-- **IV.(6.12)** (p. 265). For a compact Lie group `G` there is an integer `c` such that
`|NH/(ZH · H)| < c` for all closed subgroups `H` of `G`. -/
theorem display_IV_6_12 :
    ∃ c : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) →
      Finite (Subgroup.normalizer (H : Set G) ⧸
        (Subgroup.centralizer (H : Set G) ⊔ H).subgroupOf (Subgroup.normalizer (H : Set G))) ∧
      Nat.card (Subgroup.normalizer (H : Set G) ⧸
        (Subgroup.centralizer (H : Set G) ⊔ H).subgroupOf (Subgroup.normalizer (H : Set G))) <
          c := by
  obtain ⟨b, hb⟩ :=
    exists_forall_relIndex_centralizer_sup_le (isFiniteDimRealLieGroup_of_lieGroup I G)
  exact ⟨b + 1, fun H hH =>
    ⟨Nat.finite_of_card_ne_zero (hb H hH).1, Nat.lt_succ_of_le (hb H hH).2⟩⟩

/-- **Theorem IV.(6.9)** (p. 264). Let `G` be a compact Lie group. There is an integer `b` such that
for each closed subgroup `H` of `G` the index `|WH : (WH)₀|` is finite and less than `b`. -/
theorem theorem_IV_6_9 [IsTopologicalGroup G] :
    ∃ b : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) →
      (Subgroup.connectedComponentOfOne (Subgroup.normalizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G)))).index ≠ 0 ∧
      (Subgroup.connectedComponentOfOne (Subgroup.normalizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G)))).index < b := by
  obtain ⟨b, hb⟩ :=
    exists_forall_index_weylGroup_le (isFiniteDimRealLieGroup_of_lieGroup I G)
  exact ⟨b + 1, fun H hH => ⟨(hb H hH).1, Nat.lt_succ_of_le (hb H hH).2⟩⟩

end Lie

/-- **Proposition IV.(6.14)** (p. 266). There is an integer `c`, depending only on `|G/G₀|` and
`dim G`, such that a finite centre `C(G)` of a compact Lie group `G` has order less than `c`: here
`c` is a function of these two numbers. -/
theorem proposition_IV_6_14 :
    ∃ c : ℕ → ℕ → ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G] [IsTopologicalGroup G],
      Finite (Subgroup.center G) → Nat.card (Subgroup.center G) <
        c (Subgroup.connectedComponentOfOne G).index (finrank ℝ E) := by
  refine ⟨fun k d => k * (k * (3 ^ d).factorial) ^ d + 1, ?_⟩
  intro E _ _ _ MG _ I G _ _ _ _ _ _ hC
  exact Nat.lt_succ_of_le (card_center_le I le_rfl le_rfl)

end TomDieck
