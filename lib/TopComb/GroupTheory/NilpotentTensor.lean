module

public import TopComb.GroupTheory.DimensionRestriction

/-!
# External tensor products of dimension functions

For finite groups A and B the fixed dimension of the external tensor
product of two virtual representations at H × K is the product of their
fixed dimensions at H and K. We use the two projection homomorphisms and
factor the character sum. The groups and the coefficient field may lie in
different universes. This supplies the product step in tom Dieck III(5.4).
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti
open scoped Classical

variable {A : Type*} {B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
  {k : Type*} [Field k] [CharZero k]

/-- The external tensor product in the virtual representation ring. -/
def externalTensor (x : repRing k A) (y : repRing k B) : repRing k (A × B) :=
  repRingRes k (MonoidHom.fst A B) x * repRingRes k (MonoidHom.snd A B) y

omit [Fintype A] [Fintype B] [CharZero k] in
theorem character_externalTensor (x : repRing k A) (y : repRing k B) (p : A × B) :
    repRingCharacter k (A × B) (externalTensor x y) p =
      repRingCharacter k A x p.1 * repRingCharacter k B y p.2 := by
  rw [externalTensor, map_mul, Pi.mul_apply, repRingCharacter_repRingRes_apply,
    repRingCharacter_repRingRes_apply]
  rfl

/-- Fixed dimensions of an external tensor product multiply on product subgroups. -/
theorem dim_externalTensor (x : repRing k A) (y : repRing k B) (H : Subgroup A)
    (K : Subgroup B) :
    dim k (A × B) (externalTensor x y) (H.prod K) = dim k A x H * dim k B y K := by
  apply unique_average
  calc
    _ = ∑ p : H × K, repRingCharacter k A x p.1 * repRingCharacter k B y p.2 :=
      Fintype.sum_equiv (H.prodEquiv K).toEquiv _ _ fun p =>
        character_externalTensor x y p.val
    _ = (∑ h : H, repRingCharacter k A x h) * (∑ g : K, repRingCharacter k B y g) := by
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
    _ = _ := by
      rw [sum_character, sum_character, Nat.card_congr (H.prodEquiv K).toEquiv,
        Nat.card_prod, Nat.cast_mul, Int.cast_mul, mul_mul_mul_comm]

/-- Any two realizable virtual dimension functions have a realizable external product. -/
theorem dimensions_prod {f : Subgroup A → ℤ} {g : Subgroup B → ℤ}
    (hf : f ∈ dimensions k A) (hg : g ∈ dimensions k B) :
    ∃ t ∈ dimensions k (A × B), ∀ H : Subgroup A, ∀ K : Subgroup B,
      t (H.prod K) = f H * g K := by
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, rfl⟩ := hg
  exact ⟨_, LinearMap.mem_range_self _ (externalTensor x y), dim_externalTensor x y⟩

/-- All fixed dimensions of the multiplicative unit are one. -/
theorem dim_unit (H : Subgroup A) : dim k A 1 H = 1 := by
  apply unique_average
  simp [Nat.card_eq_fintype_card]

/-- Inflate a dimension function from B along the second projection. -/
theorem dimensions_inflate_right (k : Type*) [Field k] [CharZero k]
    (A : Type*) [Group A] [Fintype A] {B : Type*} [Group B] [Fintype B]
    {g : Subgroup B → ℤ} (hg : g ∈ dimensions k B) :
    ∃ t ∈ dimensions k (A × B), ∀ H : Subgroup A, ∀ K : Subgroup B,
      t (H.prod K) = g K := by
  obtain ⟨t, ht, he⟩ := dimensions_prod (show dim k A 1 ∈ dimensions k A from
    LinearMap.mem_range_self _ _) hg
  exact ⟨t, ht, fun H K => by rw [he, dim_unit, one_mul]⟩

end TopComb.BorelSmith
