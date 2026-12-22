module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Complement

/-!
# Splitting off an odd Sylow subgroup

For the nilpotent induction in tom Dieck III(5.4), take a prime divisor of
the index of a Sylow two-subgroup. Its Sylow subgroup is normal and has a
normal complement, since a finite nilpotent group has a normal subgroup of
every order dividing the group order. Multiplication gives the direct
product isomorphism.
-/

@[expose] public section

namespace TopComb.BorelSmith

open Subgroup

universe u

variable {G : Type u} [Group G] [Fintype G] [Group.IsNilpotent G]

omit [Group.IsNilpotent G] in
private theorem direct_product_of_coprime (A B : Subgroup G) [A.Normal] [B.Normal]
    (hcard : Nat.card A * Nat.card B = Nat.card G) (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nonempty (G ≃* (A × B)) := by
  have hc : A.IsComplement' B := isComplement'_of_coprime hcard hcop
  let f : A × B → G := fun x => x.1.val * x.2.val
  have hmul (x y : A × B) : f (x * y) = f x * f y := by
    have h := commute_of_normal_of_disjoint A B inferInstance inferInstance hc.disjoint
      y.1.val x.2.val y.1.property x.2.property
    change x.1.val * y.1.val * (x.2.val * y.2.val) = x.1.val * x.2.val * (y.1.val * y.2.val)
    rw [mul_assoc, ← mul_assoc y.1.val, h.eq, mul_assoc, mul_assoc]
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' f hmul) hc).symm⟩

/-- A finite nilpotent group that is not a two-group splits as the product
of a nontrivial odd Sylow subgroup and a strictly smaller nilpotent group
of coprime order. The complement may be trivial. -/
theorem split_odd_sylow (h2 : ¬ IsPGroup 2 G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A B : Subgroup G),
      p ≠ 2 ∧ IsPGroup p A ∧ Group.IsNilpotent B ∧
      (Nat.card A).Coprime (Nat.card B) ∧ Nat.card B < Nat.card G ∧ Nonempty (G ≃* (A × B)) := by
  obtain T : Sylow 2 G := Classical.arbitrary ..
  have ht : T.index ≠ 1 := by
    intro he
    have h := T.isPGroup
    rw [index_eq_one.mp he] at h
    exact h2 (h.of_equiv topEquiv)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht
  have hodd : p ≠ 2 := fun h => T.not_dvd_index (h ▸ hd)
  have : Fact p.Prime := ⟨hp⟩
  obtain P : Sylow p G := Classical.arbitrary ..
  obtain ⟨B,hB,hN⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card P.index_dvd_card
  have hc : Nat.card P * Nat.card B = Nat.card G := hB.symm ▸ P.card_mul_index
  have hcop : (Nat.card P).Coprime (Nat.card B) := hB.symm ▸ P.card_coprime_index
  have hP : 1 < Nat.card P := (one_lt_card_iff_ne_bot _).mpr
    (P.ne_bot_of_dvd_card (hd.trans T.index_dvd_card))
  refine ⟨p, inferInstance, P, B, hodd, P.isPGroup, inferInstance, hcop, ?_,
    direct_product_of_coprime P B hc hcop⟩
  rw [← hc]
  exact lt_mul_of_one_lt_left Nat.card_pos hP

end TopComb.BorelSmith
