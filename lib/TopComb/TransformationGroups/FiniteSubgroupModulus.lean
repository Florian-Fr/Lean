module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The common multiple of finite subgroup orders

The intersection of the subgroups of multiples in ℤ has a canonical
nonnegative generator, its index. This also handles unbounded orders,
for which the intersection is trivial and the generator is zero.
This gives a modulus for comparison by restriction to finite subgroups
as in Kushkuley and Balanov, Corollary 2.9 (p. 39).
-/

@[expose] public section

noncomputable section

namespace TopComb

/-- The least common multiple of the orders of all finite subgroups,
with value zero if these orders are unbounded. -/
def finiteSubgroupModulus (G : Type*) [Group G] : ℕ :=
  (⨅ H : Subgroup G, ⨅ _ : Finite H, AddSubgroup.zmultiples (Nat.card H : ℤ)).index

variable {G : Type*} [Group G]

theorem finiteSubgroupModulus_dvd_iff {z : ℤ} :
    (finiteSubgroupModulus G : ℤ) ∣ z ↔
      ∀ H : Subgroup G, Finite H → (Nat.card H : ℤ) ∣ z := by
  have h (D : AddSubgroup ℤ) : AddSubgroup.zmultiples (D.index : ℤ) = D := by
    obtain ⟨a, rfl⟩ := D.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
    rw [Int.index_zmultiples, Int.zmultiples_natAbs]
  rw [← Int.mem_zmultiples_iff, finiteSubgroupModulus, h]
  simp only [AddSubgroup.mem_iInf, Int.mem_zmultiples_iff]

theorem finiteSubgroupModulus_dvd_nat_iff {d : ℕ} :
    finiteSubgroupModulus G ∣ d ↔ ∀ H : Subgroup G, Finite H → Nat.card H ∣ d := by
  rw [← Int.natCast_dvd_natCast, finiteSubgroupModulus_dvd_iff]
  simp only [Int.natCast_dvd_natCast]

/-- For finite groups the largest subgroup already determines the modulus. -/
theorem finiteSubgroupModulus_eq_card (G : Type*) [Group G] [Finite G] :
    finiteSubgroupModulus G = Nat.card G := by
  apply Nat.dvd_antisymm
  · exact finiteSubgroupModulus_dvd_nat_iff.mpr fun H _ => H.card_subgroup_dvd_card
  · simpa using (finiteSubgroupModulus_dvd_nat_iff (G := G)).mp dvd_rfl ⊤ inferInstance

/-- A bound on the subgroup orders gives a nonzero common multiple by
taking a factorial. -/
theorem finiteSubgroupModulus_eq_zero_iff :
    finiteSubgroupModulus G = 0 ↔ ∀ n : ℕ, ∃ H : Subgroup G, Finite H ∧ n < Nat.card H := by
  constructor
  · intro he n
    by_contra! hb
    have hd : finiteSubgroupModulus G ∣ n.factorial := by
      refine finiteSubgroupModulus_dvd_nat_iff.mpr fun H hf => ?_
      exact Nat.dvd_factorial Nat.card_pos (hb H hf)
    exact (Nat.factorial_ne_zero n) (zero_dvd_iff.mp (he ▸ hd))
  · intro h
    obtain ⟨H, hf, hl⟩ := h (finiteSubgroupModulus G)
    by_contra hn
    exact hl.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((finiteSubgroupModulus_dvd_nat_iff (G := G)).mp dvd_rfl H hf))

/-- An algebraic embedding transfers all divisibility constraints on degrees. -/
theorem finiteSubgroupModulus_dvd_of_injective {K : Type*} [Group K]
    (f : G →* K) (hf : Function.Injective f) :
    finiteSubgroupModulus G ∣ finiteSubgroupModulus K := by
  refine finiteSubgroupModulus_dvd_nat_iff.mpr fun H hH => ?_
  have e := H.equivMapOfInjective f hf
  have : Finite (H.map f) := Finite.of_equiv _ e.toEquiv
  rw [Nat.card_congr e.toEquiv]
  exact (finiteSubgroupModulus_dvd_nat_iff (G := K)).mp dvd_rfl _ this

theorem finiteSubgroupModulus_congr {K : Type*} [Group K] (e : G ≃* K) :
    finiteSubgroupModulus G = finiteSubgroupModulus K :=
  Nat.dvd_antisymm (finiteSubgroupModulus_dvd_of_injective e.toMonoidHom e.injective)
    (finiteSubgroupModulus_dvd_of_injective e.symm.toMonoidHom e.symm.injective)

end TopComb
