module

public import TopComb.Dimension.Dold
public import TopComb.Dimension.PaperLib
public import TopComb.TransformationGroups.LargeFiniteSubgroups
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Restriction to finite subgroups in the free-target dimension bound

For a nontrivial compact Lie group one finite subgroup suffices for Dold's
dimension estimate. For an infinite compact Lie group the availability of a
cyclic subgroup of each positive order also detects units in the integers.
Both facts are used in Corollary 2.7 of Kushkuley and Balanov.
-/

@[expose] public section

open TopologicalSpace

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- Dold's dimension estimate for nontrivial compact Lie groups. Only continuity
of each group element is needed. -/
theorem GIndex.isEmpty_equivariantMap_of_hasCoveringDimLE_lie [Nontrivial G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [TopologicalSpace Y] [ParacompactSpace Y] [T2Space Y] [MulAction G Y]
    [ContinuousConstSMul G Y] {n : ℕ} (hX : IsConnBelow (n + 1) X)
    (hfree : IsFreeAction G Y) (hdim : HasCoveringDimLE Y n) :
    IsEmpty (EquivariantMap G X Y) := by
  have hd := coveringDimLE_iff_hasCoveringDimLE.mpr hdim
  rcases finite_or_infinite G with h | h
  · exact isEmpty_equivariantMap_of_coveringDimLE hX hfree hd
  obtain ⟨H, hfin, hlt⟩ := exists_large_finite_subgroup hG 1
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hlt
  have : ContinuousConstSMul H X := ⟨fun g => continuous_const_smul (g : G)⟩
  have : ContinuousConstSMul H Y := ⟨fun g => continuous_const_smul (g : G)⟩
  have hf : IsFreeAction H Y := fun {g _} hg => Subtype.ext (hfree (g := (g : G)) hg)
  exact ⟨fun f => (isEmpty_equivariantMap_of_coveringDimLE hX hf hd).false
    ⟨f.toContinuousMap, fun g x => f.map_smul' g x⟩⟩

/-- An integer prime to the orders of every finite subgroup of an infinite
compact Lie group is a unit. -/
theorem isUnit_of_isCoprime_finite_subgroup_card [Infinite G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {z : ℤ}
    (h : ∀ H : Subgroup G, Finite H → IsCoprime z (Nat.card H : ℤ)) : IsUnit z := by
  have hc (n : ℕ) (hn : 0 < n) : IsCoprime z (n : ℤ) := by
    obtain ⟨g, hg⟩ := exists_orderOf_eq_of_infinite_compactLieGroup hG hn
    have he : Nat.card (Subgroup.zpowers g) = n := (Nat.card_zpowers g).trans hg
    rw [← he]
    exact h _ (Nat.finite_of_card_ne_zero (he.symm ▸ hn.ne'))
  by_cases hz : z = 0
  · have h2 := hc 2 (by decide)
    rw [hz, isCoprime_zero_left, Int.isUnit_iff] at h2
    omega
  apply (hc z.natAbs (Int.natAbs_pos.mpr hz)).isUnit_of_dvd
  rw [Int.natCast_natAbs]
  exact (dvd_abs z z).mpr (dvd_refl z)

end TopComb
