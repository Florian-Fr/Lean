module

public import TopComb.GroupTheory.ExteriorCongruence
public import TopComb.GroupTheory.AdamsNorm

/-!
# Rationality of sums of character quotients

An Adams product clears the denominators simultaneously on every generator
of a cyclic group. This product has constant nonzero character there, and
Möbius inversion shows that the sum of any virtual character over those
generators is integral. This proves rationality of the numbers of II (5.10)
without a choice of roots of unity.
-/

@[expose] public section

noncomputable section

open TauCeti Subgroup Finset ArithmeticFunction
open scoped Classical

namespace TopComb.ExteriorCharacters

open BorelSmith

variable {k G : Type*} [Field k] [CharZero k] [Group G] [Fintype G]

/-- Product of the coprime Adams transforms. -/
def adamsProduct (x : repRing k G) : repRing k G :=
  ∏ a : AdamsUnits G, adamsUnit a x

theorem divides_adamsProduct (x : repRing k G) : x ∣ adamsProduct x := by
  unfold adamsProduct
  have h := dvd_prod_of_mem (fun a : AdamsUnits G => adamsUnit a x) (mem_univ 1)
  rwa [adamsUnit_one] at h

theorem adamsProduct_fixed (x : repRing k G) (a : AdamsUnits G) :
    adamsUnit a (adamsProduct x) = adamsProduct x := by
  rw [adamsProduct, map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft a) _ _ fun b => (adamsUnit_mul a b x).symm

theorem adamsProduct_eq (x : repRing k G) {g t : G}
    (hg : orderOf g = Nat.card G) (ht : orderOf t = Nat.card G) :
    repRingCharacter k G (adamsProduct x) t = repRingCharacter k G (adamsProduct x) g := by
  have he : zpowers t = zpowers g := by
    have hf (z : G) (hz : orderOf z = Nat.card G) : zpowers z = ⊤ :=
      Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, Nat.card_zpowers, hz])
    rw [hf t ht, hf g hg]
  obtain ⟨a, rfl⟩ := exists_unit_pow_of_zpowers_eq he
  rw [← character_adams]
  exact congrArg (fun y => repRingCharacter k G y g) (adamsProduct_fixed x a)

theorem adamsProduct_ne_zero (x : repRing k G)
    (hx : ∀ g, orderOf g = Nat.card G → repRingCharacter k G x g ≠ 0)
    {g : G} (hg : orderOf g = Nat.card G) :
    repRingCharacter k G (adamsProduct x) g ≠ 0 := by
  change atElement k g (adamsProduct x) ≠ 0
  rw [adamsProduct, map_prod, Finset.prod_ne_zero_iff]
  intro a _
  change repRingCharacter k G (adams a.val.val x) g ≠ 0
  rw [character_adams]
  apply hx
  rw [orderOf_pow, hg, (ZMod.val_coe_unit_coprime a).symm.gcd_eq_one, Nat.div_one]

/-- Generator sums are integers, including for virtual characters. -/
theorem generator_sum_int [IsCyclic G] (x : repRing k G) :
    ∃ z : ℤ, (∑ t : G, if orderOf t = Nat.card G then repRingCharacter k G x t else 0) = z := by
  refine ⟨∑ D : Subgroup G, moebius D.index * (Nat.card D : ℤ) * dim k G x D, ?_⟩
  rw [sum_generators_of_cyclic, Int.cast_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [sum_character, zsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]

/-- Rationality for the quotient of any two virtual characters whose
denominator is nonzero on the generators. -/
theorem generator_quotient_rat [IsCyclic G] (x y : repRing k G)
    (hy : ∀ g, orderOf g = Nat.card G → repRingCharacter k G y g ≠ 0) :
    ∃ q : ℚ, (∑ t : G, if orderOf t = Nat.card G then
      repRingCharacter k G x t / repRingCharacter k G y t else 0) = q := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  have ho := orderOf_eq_card_of_zpowers_eq_top hg
  let S := Finset.univ.filter fun t : G => orderOf t = Nat.card G
  have hs : (S.card : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, ho⟩⟩).ne'
  obtain ⟨z, hz⟩ := divides_adamsProduct y
  obtain ⟨a, ha⟩ := generator_sum_int (x * z)
  obtain ⟨b, hb⟩ := generator_sum_int (adamsProduct y)
  rw [← Finset.sum_filter] at ha hb
  have hden : (S.card : k) * repRingCharacter k G (adamsProduct y) g = (b : k) := by
    rw [← hb]
    convert_to (∑ _t ∈ S, repRingCharacter k G (adamsProduct y) g) = _ using 1
    · rw [sum_const, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun _ ht => (adamsProduct_eq y ho (mem_filter.mp ht).2).symm
  have hn := adamsProduct_ne_zero y hy ho
  refine ⟨(a : ℚ) * S.card / b, ?_⟩
  rw [← Finset.sum_filter, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    Rat.cast_intCast, ← hden, mul_comm (a : k), mul_div_mul_left _ _ hs, eq_div_iff hn, ← ha,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← adamsProduct_eq y ho (mem_filter.mp ht).2, hz, map_mul, map_mul, Pi.mul_apply,
    Pi.mul_apply, ← mul_assoc, div_mul_cancel₀ _ (hy t (mem_filter.mp ht).2)]

end TopComb.ExteriorCharacters
