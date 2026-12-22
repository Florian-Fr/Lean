module

public import TopComb.GroupTheory.AdamsOperations
public import Mathlib.Data.ZMod.Units

/-!
# Coprime Adams operations and the fixed dimension kernel

The unit group modulo |G| acts on the representation ring by Adams automorphisms.
A virtual representation has zero dimension function exactly when the sum of its
translates vanishes. The forward implication uses Möbius inversion on cyclic
subgroups and the transitivity of the units on the generators of each subgroup.
-/

@[expose] public section

noncomputable section

open TauCeti Subgroup
open scoped Classical

namespace TopComb.BorelSmith

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

abbrev AdamsUnits (G : Type*) := (ZMod (Nat.card G))ˣ

lemma adams_mod_card (n : ℕ) (x : repRing k G) :
    adams (n % Nat.card G) x = adams n x := by
  apply repRingCharacter_injective
  ext g
  rw [character_adams, character_adams, Nat.card_eq_fintype_card, pow_mod_card]

lemma adams_unit_mul (a b : AdamsUnits G) (x : repRing k G) :
    adams (a * b).val.val x = adams a.val.val (adams b.val.val x) := by
  rw [Units.val_mul, ZMod.val_mul, adams_mod_card, adams_mul]

lemma adams_unit_one (x : repRing k G) : adams (1 : AdamsUnits G).val.val x = x := by
  rw [Units.val_one, ZMod.val_one_eq_one_mod, adams_mod_card, adams_one]

/-- The automorphisms indexed by units modulo |G|. -/
def adamsUnit (a : AdamsUnits G) : repRing k G ≃+* repRing k G where
  toFun := adams a.val.val
  invFun := adams a⁻¹.val.val
  left_inv x := by rw [← adams_unit_mul, inv_mul_cancel, adams_unit_one]
  right_inv x := by rw [← adams_unit_mul, mul_inv_cancel, adams_unit_one]
  map_add' := map_add _
  map_mul' := map_mul _

lemma adamsUnit_mul (a b : AdamsUnits G) (x : repRing k G) :
    adamsUnit (a * b) x = adamsUnit a (adamsUnit b x) := adams_unit_mul a b x

lemma adamsUnit_one (x : repRing k G) : adamsUnit (1 : AdamsUnits G) x = x :=
  adams_unit_one x

lemma adamsUnit_of_coprime {n : ℕ} (hn : n.Coprime (Nat.card G)) (x : repRing k G) :
    adamsUnit (ZMod.unitOfCoprime n hn) x = adams n x := by
  change adams (ZMod.unitOfCoprime n hn).val.val x = _
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, adams_mod_card]

lemma adamsUnit_sub_mem (a : AdamsUnits G) (x : repRing k G) :
    adamsUnit a x - x ∈ adamsDifferences k G := by
  rw [← neg_sub, neg_mem_iff, adamsDifferences_eq_span]
  exact Submodule.subset_span ⟨a.val.val, x, (ZMod.val_coe_unit_coprime a).symm, rfl⟩

/-- Units modulo the group order act transitively on the generators of each cyclic subgroup. -/
theorem exists_unit_pow_of_zpowers_eq {g h : G} (hgh : zpowers h = zpowers g) :
    ∃ a : AdamsUnits G, g ^ a.val.val = h := by
  have hh : h ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hgh.le (mem_zpowers h))
  obtain ⟨n, rfl⟩ := hh
  have he : orderOf (g ^ n) = orderOf g := by rw [← Nat.card_zpowers, hgh, Nat.card_zpowers]
  rw [orderOf_pow] at he
  have hc : n.Coprime (orderOf g) :=
    (Nat.coprime_iff_gcd_eq_one.mpr ((Nat.div_eq_self.mp he).resolve_left (orderOf_pos g).ne')).symm
  obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective (orderOf_dvd_natCard g) (ZMod.unitOfCoprime n hc)
  use a
  have hv : a.val.val ≡ n [MOD orderOf g] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h := congrArg Units.val ha
    rw [ZMod.unitsMap_def, Units.coe_map, ZMod.coe_unitOfCoprime] at h
    rw [← map_natCast (ZMod.castHom (orderOf_dvd_natCard g) (ZMod (orderOf g))),
      ZMod.natCast_zmod_val]
    exact h
  exact (pow_mod_orderOf g a.val.val).symm.trans ((congrArg (g ^ ·) hv).trans (pow_mod_orderOf g n))

/-- The norm for the Adams action. -/
def adamsNorm (x : repRing k G) : repRing k G :=
  ∑ a : AdamsUnits G, adamsUnit a x

lemma adamsNorm_fixed (a : AdamsUnits G) (x : repRing k G) :
    adamsUnit a (adamsNorm x) = adamsNorm x := by
  rw [adamsNorm, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => (adamsUnit_mul a b x).symm

lemma dim_adamsNorm (x : repRing k G) :
    dim k G (adamsNorm x) = Fintype.card (AdamsUnits G) • dim k G x := by
  rw [adamsNorm, map_sum]
  convert_to (∑ _a : AdamsUnits G, dim k G x) = _ using 1
  · exact Finset.sum_congr rfl fun a _ => dim_adams (ZMod.val_coe_unit_coprime a) x
  rw [Finset.sum_const, Finset.card_univ]

lemma genSum_eq_zero_of_dim_eq_zero {x : repRing k G} (hx : dim k G x = 0)
    (C : Subgroup G) [IsCyclic C] : genSum (repRingCharacter k G x) C = 0 := by
  rw [genSum_eq_sum_full_order, sum_generators_of_cyclic (fun h : C => repRingCharacter k G x h)]
  refine Finset.sum_eq_zero fun D _ => ?_
  change ArithmeticFunction.moebius D.index • (∑ t : D, repRingCharacter k G x (C.subtype t)) = 0
  rw [sum_character_map x C.subtype C.subtype_injective D, hx, Pi.zero_apply,
    Int.cast_zero, mul_zero, smul_zero]

/-- Averaging over the Adams group kills exactly the fixed-dimension kernel. -/
theorem adamsNorm_eq_zero_iff (x : repRing k G) :
    adamsNorm x = 0 ↔ dim k G x = 0 := by
  constructor
  · intro h
    have he := dim_adamsNorm x
    rw [h, map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left Fintype.card_pos.ne'
  · intro h
    apply repRingCharacter_injective
    rw [map_zero]
    ext g
    have hd : dim k G (adamsNorm x) = 0 := by rw [dim_adamsNorm, h, smul_zero]
    have hsum := genSum_eq_zero_of_dim_eq_zero hd (zpowers g)
    let S := Finset.univ.filter (fun t : G => zpowers t = zpowers g)
    have hS : S.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have he : (∑ t ∈ S, repRingCharacter k G (adamsNorm x) t) =
        ∑ _t ∈ S, repRingCharacter k G (adamsNorm x) g := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨a, rfl⟩ := exists_unit_pow_of_zpowers_eq (Finset.mem_filter.mp ht).2
      rw [← character_adams]
      exact congrArg (fun y => repRingCharacter k G y g) (adamsNorm_fixed a x)
    change (∑ t ∈ S, repRingCharacter k G (adamsNorm x) t) = 0 at hsum
    rw [he, Finset.sum_const, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hS.card_pos.ne')

end TopComb.BorelSmith
