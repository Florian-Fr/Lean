module

public import TopComb.BurnsideRingLie.MaximalTorusOrbits
public import TopComb.LieGroups.BoundedWeylGroups.MaximalRank

/-! # The Hopf–Samelson formulas for homogeneous spaces -/

@[expose] public section

open Set TauCeti.Lie

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] {H T : Subgroup G}

/-- Vanishing of the Euler characteristic detects a strict rank drop. -/
theorem eulerChar_quotient_eq_zero_iff_lieRank_lt
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G)) :
    Cech.eulerChar (G ⧸ H) ∅ = 0 ↔ lieRank H < lieRank (⊤ : Subgroup G) := by
  rw [lt_iff_le_and_ne, and_iff_right (lieRank_mono hG le_top), ← not_iff_not,
    not_not]
  rw [show (¬ Cech.eulerChar (G ⧸ H) ∅ = 0) ↔ _ from eulerChar_quotient_ne_zero_iff hG hH]
  refine ⟨?_, exists_isMaximalTorus_le_of_lieRank_eq hG⟩
  rintro ⟨S, hS, hSH⟩
  refine le_antisymm (lieRank_mono hG le_top) ?_
  have h := coveringDim_le_lieRank hG hS.isTorus hSH
  rw [coveringDim_eq_lieRank_of_isMaximalTorus hG hS] at h
  exact_mod_cast h

/-- A common maximal torus gives the exact Weyl group order formula, without division. -/
theorem eulerChar_quotient_mul_card_weyl (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hT : IsMaximalTorus T) (hTH : T ≤ H) :
    Cech.eulerChar (G ⧸ H) ∅ * (Nat.card (NormalizerQuotient (T.subgroupOf H)) : ℤ) =
      Nat.card (NormalizerQuotient T) := by
  rw [eulerChar_quotient_eq_relIndex hG hT hH hTH, ← Nat.cast_mul]
  congr 1
  let N := Subgroup.normalizer (T : Set G)
  change H.relIndex N * (T.subgroupOf H).relIndex
    (Subgroup.normalizer (T.subgroupOf H : Set H)) = T.relIndex N
  rw [← Subgroup.subgroupOf_normalizer_eq hTH, ← Subgroup.inf_subgroupOf_right N H,
    Subgroup.relIndex_subgroupOf inf_le_right, inf_comm N, mul_comm,
    Subgroup.relIndex_inf_mul_relIndex, inf_of_le_left hTH]

/-- Equal rank supplies a torus maximal in both groups, with the order formula
for their two Weyl groups. -/
theorem exists_common_maximalTorus_eulerChar (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hr : lieRank H = lieRank (⊤ : Subgroup G)) :
    ∃ S : Subgroup G, IsMaximalTorus S ∧ IsMaximalTorusOf H S ∧
      Cech.eulerChar (G ⧸ H) ∅ * (Nat.card (NormalizerQuotient (S.subgroupOf H)) : ℤ) =
        Nat.card (NormalizerQuotient S) := by
  obtain ⟨S, hS, hSH⟩ := exists_isMaximalTorus_le_of_lieRank_eq hG hr
  exact ⟨S, hS, isMaximalTorusOf_of_forall hS.isTorus hSH
    (fun _ hT hST _ => (hS.eq_of_le hT hST).symm), eulerChar_quotient_mul_card_weyl hG hH hS hSH⟩

end TopComb
