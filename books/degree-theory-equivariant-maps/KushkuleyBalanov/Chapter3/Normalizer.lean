module

public import KushkuleyBalanov.Chapter1.Actions
public import TopComb.TransformationGroups.MaximalRankOrbits
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
public import Mathlib.GroupTheory.Index

/-!
# Chapter 3, §3.1. Normalizer indices

For H ≤ K, the orbit of the identity coset in G/K under N(H) has
cardinality |N(H,K)|. If H is a maximal torus, this orbit consists of
all H-fixed cosets. This gives the finiteness assertion of Remark 3.1
for every closed subgroup of maximal rank.
-/

@[expose] public section

open Set MulAction TopComb TauCeti.Lie
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {H K : Subgroup G}

local notation "N" S => Subgroup.normalizer (S : Set G)

/-- The space N(H,K) of cosets of N(H) ∩ K in N(H) (p. 44). -/
abbrev normalizerCosets (H K : Subgroup G) := (N H) ⧸ K.subgroupOf (N H)

/-- The group W(K,H) of p. 44 when H ≤ K. -/
abbrev relativeWeyl (K H : Subgroup G) :=
  (K ⊓ N H : Subgroup G) ⧸ H.subgroupOf (K ⊓ N H)

/-- The multiplicity used in the degree formula. -/
theorem card_normalizerCosets (H K : Subgroup G) :
    Nat.card (normalizerCosets H K) = K.relIndex (N H) := rfl

/-- The factorization |W(K,H)| · |N(H,K)| = |W(H)| of p. 44. -/
theorem card_relativeWeyl_mul (h : H ≤ K) :
    Nat.card (relativeWeyl K H) * Nat.card (normalizerCosets H K) = Nat.card (WeylGroup H) := by
  change H.relIndex (K ⊓ N H) * K.relIndex (N H) = H.relIndex (N H)
  rw [Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.mpr h]

/-- **Remark 3.1** (p. 49). Each multiplicity is a divisor of the Weyl group order. -/
theorem remark_3_1 (h : H ≤ K) [Finite (WeylGroup H)] :
    Finite (normalizerCosets H K) ∧ Nat.card (normalizerCosets H K) ∣ Nat.card (WeylGroup H) := by
  have hd := dvd_of_mul_left_eq _ (card_relativeWeyl_mul h)
  exact ⟨Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hd), hd⟩

theorem card_normalizerCosets_bot (K : Subgroup G) :
    Nat.card (normalizerCosets ⊥ K) = K.index := by
  rw [card_normalizerCosets, Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right]

/-- The canonical inclusion N(H,K) → G/K. -/
def normalizerCosetMap (H K : Subgroup G) : normalizerCosets H K → G ⧸ K :=
  Quotient.map' (fun n => (n : G)) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact h

theorem normalizerCosetMap_injective (H K : Subgroup G) :
    Function.Injective (normalizerCosetMap H K) := by
  intro a b h
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  change ((a.val : G ⧸ K) = b.val) at h
  rw [QuotientGroup.eq] at h ⊢
  exact h

theorem range_normalizerCosetMap_subset (h : H ≤ K) :
    range (normalizerCosetMap H K) ⊆ fixedPoints H (G ⧸ K) := by
  rintro _ ⟨q, rfl⟩ t
  induction q using QuotientGroup.induction_on with | H n => ?_
  change t.val • ((n.val : G) : G ⧸ K) = n.val
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, mul_inv_rev]
  apply h
  have hu := (Subgroup.mem_normalizer_iff.mp ((N H).inv_mem n.property) t.val⁻¹).mp
    (H.inv_mem t.property)
  simpa using hu

variable [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {T : Subgroup G} (hT : IsMaximalTorus T) (hK : IsClosed (K : Set G)) (hle : T ≤ K)

include hG hT hK hle

/-- The T-fixed part of G/K is precisely the N(T)-orbit of the identity coset. -/
theorem range_normalizerCosetMap_maximalTorus :
    range (normalizerCosetMap T K) = fixedPoints T (G ⧸ K) := by
  have hm : IsMaximalTorusOf K T :=
    isMaximalTorusOf_of_forall hT.isTorus hle fun _ hs h _ => (hT.eq_of_le hs h).symm
  refine Subset.antisymm (range_normalizerCosetMap_subset hle) ?_
  intro x hx
  induction x using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨n, hn, he⟩ := hm.exists_normalizer_smul hG hK (g := g) fun t ht => hx ⟨t, ht⟩
  exact ⟨QuotientGroup.mk (⟨n, hn⟩ : N T), he⟩

/-- **Lemma 3.9**, the fixed-coset count in Borel's formula (p. 72). -/
theorem lemma_3_9_fixed_cosets :
    Nat.card (fixedPoints T (G ⧸ K)) = Nat.card (normalizerCosets T K) := by
  rw [← range_normalizerCosetMap_maximalTorus hG hT hK hle]
  exact (Nat.card_congr (Equiv.ofInjective _ (normalizerCosetMap_injective T K))).symm

/-- **Remark 3.1**, the maximal-rank case. Every closed subgroup containing
a maximal torus has finite Weyl group. -/
theorem remark_3_1_maximalRank : Finite (WeylGroup K) := by
  have : Finite (WeylGroup T) := by
    obtain ⟨_, d, _, hL⟩ := hG
    have : LieGroup (𝓡 d) ∞ G := hL
    exact hT.finite_normalizerQuotient (𝓡 d)
  have := (remark_3_1 hle).1
  have hf : (fixedPoints T (G ⧸ K)).Finite := by
    rw [← range_normalizerCosetMap_maximalTorus hG hT hK hle]
    exact finite_range _
  have hs : range (normalizerCosetMap K K) ⊆ fixedPoints T (G ⧸ K) :=
    fun _ hx t => range_normalizerCosetMap_subset le_rfl hx ⟨t, hle t.2⟩
  have := hf.to_subtype
  exact Finite.of_injective _ ((normalizerCosetMap_injective K K).codRestrict fun x =>
    hs ⟨x, rfl⟩)

end KushkuleyBalanov
