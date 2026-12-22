module

public import TopComb.GroupTheory.NormalPlaneIndex
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral, quaternion and semidihedral presentations

For tom Dieck III(5.11), use the ordinary dihedral and quaternion groups of
Mathlib. The semidihedral case is described by generators with the usual order
and conjugation relation. The explicit quaternion embedding also gives
Exercise III(5.17).2.
-/

@[expose] public section

namespace TopComb.NormalPlane

open Subgroup

variable {G : Type*} [Group G] {a x : G} {n : ℕ} [NeZero n]

/-- Powers of the rotation in the two cosets of a cyclic subgroup. -/
private theorem rotation_data (ha : orderOf a = n) (hx : x ∉ zpowers a)
    (hinv : MulAut.conj x a = a⁻¹) :
    ∃ θ : ZMod n → G, Function.Injective θ ∧
      (∀ i : ℕ, θ i = a ^ i) ∧
      (∀ i j, θ (i + j) = θ i * θ j) ∧
      (∀ i j, θ (j - i) = (θ i)⁻¹ * θ j) ∧
      (∀ i, θ i * x = x * (θ i)⁻¹) ∧ ∀ i j, x * θ i ≠ θ j := by
  let θ : ZMod n → G := fun i => a ^ i.val
  have hcast (i : ℕ) : θ i = a ^ i := by
    dsimp [θ]
    rw [ZMod.val_natCast, ← ha, pow_mod_orderOf]
  have hadd (i j : ZMod n) : θ (i + j) = θ i * θ j := by
    change θ (i + j) = a ^ i.val * a ^ j.val
    rw [← pow_add, ← hcast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  refine ⟨θ, ?_, hcast, hadd, ?_, ?_, ?_⟩
  · intro i j h
    change a ^ i.val = a ^ j.val at h
    rw [pow_eq_pow_iff_modEq, ha, ← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
    exact h
  · intro i j
    rw [← mul_left_cancel_iff (a := θ i), ← hadd, add_sub_cancel, mul_inv_cancel_left]
  · intro i
    have hi : MulAut.conj x (θ i) = (θ i)⁻¹ := by
      change MulAut.conj x (a ^ i.val) = (a ^ i.val)⁻¹
      rw [map_pow, hinv, inv_pow]
    have hi' : MulAut.conj x (θ i)⁻¹ = θ i := by rw [map_inv, hi, inv_inv]
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hi'
    exact hi'.symm
  · intro i j h
    apply hx
    rw [← mul_inv_cancel_right x (θ i), h]
    exact (zpowers a).mul_mem (npow_mem_zpowers _ _) ((zpowers a).inv_mem (npow_mem_zpowers _ _))

/-- Realizing the quaternion relations inside any group gives an embedding. -/
theorem quaternion_embedding (ha : orderOf a = 2 * n) (hx : x ∉ zpowers a)
    (hinv : MulAut.conj x a = a⁻¹) (hxx : x ^ 2 = a ^ n) :
    ∃ f : QuaternionGroup n →* G, Function.Injective f := by
  obtain ⟨θ,hθ,hcast,hadd,hsub,hswap,hne⟩ := rotation_data ha hx hinv
  let f : QuaternionGroup n → G
    | .a i => θ i
    | .xa i => x * θ i
  have hmul (u v : QuaternionGroup n) : f (u * v) = f u * f v := by
    cases u with
    | a i =>
      cases v with
      | a j => exact hadd i j
      | xa j =>
        change x * θ (j - i) = θ i * (x * θ j)
        rw [hsub, ← mul_assoc, ← hswap, mul_assoc]
    | xa i =>
      cases v with
      | a j =>
        change x * θ (i + j) = x * θ i * θ j
        rw [hadd, mul_assoc]
      | xa j =>
        change θ (↑n + j - i) = x * θ i * (x * θ j)
        rw [add_sub_assoc, hadd, hcast, ← hxx, hsub, sq, mul_assoc x x,
          mul_assoc x (θ i), ← mul_assoc (θ i), hswap, mul_assoc x]
  refine ⟨MonoidHom.mk' f hmul, ?_⟩
  change Function.Injective f
  rintro (i | i) (j | j) h
  · exact congrArg _ (hθ h)
  · exact (hne j i h.symm).elim
  · exact (hne i j h).elim
  · exact congrArg _ (hθ (mul_left_cancel h))

/-- The dihedral presentation, with the group order fixing the size. -/
theorem dihedral_of_relations [Finite G] (ha : orderOf a = n) (hx : x ∉ zpowers a)
    (hinv : MulAut.conj x a = a⁻¹) (hxx : x ^ 2 = 1) (hcard : Nat.card G = 2 * n) :
    Nonempty (DihedralGroup n ≃* G) := by
  obtain ⟨θ,hθ,-,hadd,hsub,hswap,hne⟩ := rotation_data ha hx hinv
  let f : DihedralGroup n → G
    | .r i => θ i
    | .sr i => x * θ i
  have hmul (u v : DihedralGroup n) : f (u * v) = f u * f v := by
    cases u with
    | r i =>
      cases v with
      | r j => exact hadd i j
      | sr j =>
        change x * θ (j - i) = θ i * (x * θ j)
        rw [hsub, ← mul_assoc, ← hswap, mul_assoc]
    | sr i =>
      cases v with
      | r j =>
        change x * θ (i + j) = x * θ i * θ j
        rw [hadd, mul_assoc]
      | sr j =>
        change θ (j - i) = x * θ i * (x * θ j)
        rw [hsub, mul_assoc x (θ i), ← mul_assoc (θ i), hswap, ← mul_assoc,
          ← mul_assoc, ← sq, hxx, one_mul]
  have hinj : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (hθ h)
    · exact (hne j i h.symm).elim
    · exact (hne i j h).elim
    · exact congrArg _ (hθ (mul_left_cancel h))
  have hc : Nat.card (DihedralGroup n) = Nat.card G := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card, hcard]
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hmul)
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,hc⟩)⟩

/-- A semidihedral group of order `8n`, where `n` is a positive power of two.
The rotation has order `4n` and a complementary involution acts by the
exponent `2n − 1`. The order and nonmembership conditions force generation. -/
def IsSemidihedral (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (a x : G), let n := 2 ^ (k + 1)
    Nat.card G = 8 * n ∧ orderOf a = 4 * n ∧ x ∉ zpowers a ∧
      x ^ 2 = 1 ∧ MulAut.conj x a = a ^ (2 * n) * a⁻¹

end TopComb.NormalPlane

namespace TopComb.NormalPlane

open Subgroup

/-- Exercise III(5.17).2. The square of a rotation and the product of a
reflection and a rotation generate a generalized quaternion subgroup. -/
theorem quaternion_subgroup_of_semidihedral {G : Type*} [Group G] [Finite G]
    (hG : IsSemidihedral G) :
    ∃ (k : ℕ) (H : Subgroup G), H.index = 2 ∧ Nonempty (QuaternionGroup (2^(k+1)) ≃* H) := by
  obtain ⟨k, a, x, hg, ha, hx, hxx, hinv⟩ := hG
  let n := 2 ^ (k + 1)
  change orderOf a = 4 * n at ha
  change Nat.card G = 8 * n at hg
  change MulAut.conj x a = a ^ (2 * n) * a⁻¹ at hinv
  have hxa : x * a ∉ zpowers (a ^ 2) := by
    intro h
    exact hx (((zpowers a).mul_mem_cancel_right (mem_zpowers a)).mp
      ((zpowers_le.mpr (npow_mem_zpowers a 2)) h))
  have hs : (x * a) ^ 2 = (a ^ 2) ^ n := by
    have hm : x * a = (a ^ (2 * n) * a⁻¹) * x := mul_inv_eq_iff_eq_mul.mp hinv
    rw [sq]
    nth_rw 1 [hm]
    rw [mul_assoc, ← mul_assoc x x a, ← sq, hxx, one_mul, inv_mul_cancel_right, ← pow_mul]
  have hc : MulAut.conj (x * a) (a ^ 2) = (a ^ 2)⁻¹ := by
    rw [map_mul, MulAut.mul_apply, show MulAut.conj a (a ^ 2) = a ^ 2 by
      rw [MulAut.conj_apply, ((Commute.refl a).pow_right 2).eq, mul_inv_cancel_right],
      map_pow, hinv, ((Commute.refl a).pow_left _).inv_right.mul_pow, ← pow_mul,
      show 2 * n * 2 = 4 * n by omega, ← ha, pow_orderOf_eq_one, one_mul, inv_pow]
  have ho : orderOf (a ^ 2) = 2 * n := by
    rw [orderOf_pow_of_dvd (by decide) (by rw [ha]; omega), ha]
    omega
  obtain ⟨f, hf⟩ := quaternion_embedding ho hxa hc hs
  let e := MonoidHom.ofInjective hf
  have hcard : Nat.card f.range = 4 * n := by
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨k, f.range, ?_, ⟨e⟩⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  rw [f.range.index_mul_card, hcard, hg]
  omega

end TopComb.NormalPlane
