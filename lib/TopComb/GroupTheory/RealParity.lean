module

import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Analysis.Quaternion
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RepresentationTheory.Invariants

/-!
# Parity and quaternionic divisibility for real representations

For a cyclic generator g, the dimension drop to the fixed space is the rank of
g − 1. For an involution this image is the negative eigenspace. When the involution
is the common square of two quaternion generators, the image is a quaternion module.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open Module Subgroup
open scoped Quaternion

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem even_of_no_eigenvalue (T : End ℝ V)
    (h : ∀ (c : ℝ) (x : V), x ≠ 0 → T x = c • x → False) :
    Even (finrank ℝ V) := by
  by_contra hn
  have ho : Odd T.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree]
    exact Nat.not_even_iff_odd.mp hn
  obtain ⟨c, hc⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  obtain ⟨x, hx⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly T c).mpr hc).exists_hasEigenvector
  exact h c x hx.2 hx.apply_eq_smul

omit [FiniteDimensional ℝ V] in
private theorem stable_range {S T : End ℝ V} (h : S * T = T * S) :
    ∀ x ∈ LinearMap.range (T - 1), S x ∈ LinearMap.range (T - 1) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨S y, ?_⟩
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub]
  exact congrArg (· - S y) (LinearMap.congr_fun h.symm y)

/-- An operator of odd order has fixed space of even codimension. -/
theorem even_range_of_odd_order (T : End ℝ V) {n : ℕ} (hn : Odd n) (hT : T ^ n = 1) :
    Even (finrank ℝ (LinearMap.range (T - 1))) := by
  apply even_of_no_eigenvalue (T.restrict (stable_range (S := T) (T := T) rfl))
  intro c v hv he
  have hv' : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  have hTv : T v.val = c • v.val := congrArg Subtype.val he
  have hp (i : ℕ) : (T ^ i) v.val = c ^ i • v.val := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hTv, smul_smul, pow_succ]
  have hc : c ^ n = 1 := smul_left_injective ℝ hv' (by dsimp; rw [← hp, hT, one_apply_eq_self, one_smul])
  have hc1 : c = 1 := hn.pow_injective (by dsimp; rw [hc, one_pow])
  rw [hc1, one_smul] at hTv
  obtain ⟨w, hw⟩ := v.property
  simp only [LinearMap.sub_apply, one_apply_eq_self, sub_eq_iff_eq_add] at hw
  have hq (i : ℕ) : (T ^ i) w = (i : ℝ) • v.val + w := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hTv, hw, Nat.cast_succ, add_smul,
        one_smul, add_assoc]
  have hh := hq n
  rw [hT, one_apply_eq_self, eq_comm, add_eq_right] at hh
  exact smul_ne_zero (Nat.cast_ne_zero.mpr hn.pos.ne') hv' hh

omit [FiniteDimensional ℝ V] in
private theorem neg_on_range {T : End ℝ V} (hT : T * T = 1)
    (x : LinearMap.range (T - 1)) : T x.val = -x.val := by
  obtain ⟨v, hv⟩ := x.property
  rw [← hv, LinearMap.sub_apply, one_apply_eq_self, map_sub, ← mul_apply_eq_comp, hT,
    one_apply_eq_self, neg_sub]

/-- If an involution has a square root, its negative eigenspace has even dimension. -/
theorem even_range_of_square (T I : End ℝ V) (hT : T * T = 1) (hi : I * I = T) :
    Even (finrank ℝ (LinearMap.range (T - 1))) := by
  have hc : I * T = T * I := by rw [← hi, mul_assoc]
  apply even_of_no_eigenvalue (I.restrict (stable_range hc))
  intro c x hx he
  have h : I x.val = c • x.val := congrArg Subtype.val he
  have hsq : c ^ 2 = -1 := smul_left_injective ℝ
    (show x.val ≠ 0 from fun h => hx (Subtype.ext h)) (by
      dsimp
      rw [sq, ← smul_smul, ← h, ← map_smul, ← h, ← mul_apply_eq_comp, hi, neg_on_range hT, neg_one_smul])
  linarith [sq_nonneg c]

omit [FiniteDimensional ℝ V] in
/-- Quaternion generators make the negative eigenspace a left module over ℍ. -/
theorem four_dvd_range (T I J : End ℝ V) (hT : T * T = 1)
    (hi : I * I = T) (hj : J * J = T) (hji : J * I = I * J * T) :
    4 ∣ finrank ℝ (LinearMap.range (T - 1)) := by
  let W := LinearMap.range (T - 1)
  let i : End ℝ W := I.restrict (stable_range (show I * T = T * I by rw [← hi, mul_assoc]))
  let j : End ℝ W := J.restrict (stable_range (show J * T = T * J by rw [← hj, mul_assoc]))
  have hi' : i * i = -1 := by
    ext x
    change I (I x.val) = -x.val
    rw [← mul_apply_eq_comp, hi, neg_on_range hT]
  have hj' : j * j = -1 := by
    ext x
    change J (J x.val) = -x.val
    rw [← mul_apply_eq_comp, hj, neg_on_range hT]
  have hji' : j * i = -(i * j) := by
    ext x
    change J (I x.val) = -(I (J x.val))
    rw [← mul_apply_eq_comp, hji, mul_apply_eq_comp, neg_on_range hT, map_neg, mul_apply_eq_comp]
  let b : QuaternionAlgebra.Basis (End ℝ W) (-1 : ℝ) 0 (-1) :=
    ⟨i, j, i * j, by simpa using hi', by simpa using hj', rfl, by simpa using hji'⟩
  let φ : ℍ →ₐ[ℝ] End ℝ W := b.liftHom
  let _ : Module ℍ W := Module.compHom W φ.toRingHom
  have : IsScalarTower ℝ ℍ W := ⟨fun r q x => by
    change φ (r • q) x = r • φ q x
    rw [map_smul, LinearMap.smul_apply]⟩
  have hd := Module.finrank_mul_finrank ℝ ℍ W
  rw [Quaternion.finrank_eq_four] at hd
  exact ⟨_, hd.symm⟩


open QuaternionGroup in
private theorem quaternion_square {m : ℕ} [NeZero m] {z : QuaternionGroup (m * 2)}
    (hz : orderOf z = 2) : z = a ↑(m * 2) := by
  cases z with
  | xa i => rw [orderOf_xa] at hz; contradiction
  | a i =>
    have hpow : a i ^ 2 = (1 : QuaternionGroup (m * 2)) :=
      orderOf_dvd_iff_pow_eq_one.mp hz.dvd
    have hi : i + i = 0 := by
      rw [sq, a_mul_a, ← a_zero] at hpow
      exact a.inj hpow
    have hd : 2 * (m * 2) ∣ i.val + i.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, hi])
    have hne : i.val ≠ 0 := by
      intro h
      have he : i = 0 := (ZMod.val_injective _ (by rw [h, ZMod.val_zero]))
      rw [he, a_zero, orderOf_one] at hz
      contradiction
    have hb := i.val_lt
    have hle := Nat.le_of_dvd (by omega : 0 < i.val + i.val) hd
    obtain ⟨k, hk⟩ := hd
    have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
    have hk1 : k = 1 := by
      by_contra h
      have hh := Nat.mul_le_mul_left (2 * (m * 2)) (show 2 ≤ k by omega)
      omega
    rw [hk1, mul_one] at hk
    have he : i.val = m * 2 := by omega
    exact congrArg QuaternionGroup.a ((ZMod.natCast_zmod_val i).symm.trans (congrArg Nat.cast he))

/-- An involution of a generalized quaternion group has two square roots
whose commutator is that involution. -/
theorem quaternion_roots {Q : Type*} [Group Q] {k : ℕ}
    (e : Q ≃* QuaternionGroup (2 ^ (k + 1))) (z : Q) (hz : orderOf z = 2) :
    ∃ i j : Q, i * i = z ∧ j * j = z ∧ j * i = i * j * z := by
  rw [pow_succ] at e
  let m := 2 ^ k
  let i : QuaternionGroup (m * 2) := QuaternionGroup.a m
  let j : QuaternionGroup (m * 2) := QuaternionGroup.xa 0
  have he : e z = QuaternionGroup.a ↑(m * 2) := quaternion_square ((e.orderOf_eq z).trans hz)
  have hi : i * i = e z := by
    rw [he]
    simp [i, mul_two]
  have hj : j * j = e z := by rw [he, ← sq, QuaternionGroup.xa_sq]
  have hij : i * j * i = j := by simp [i, j]
  refine ⟨e.symm i, e.symm j, ?_, ?_, ?_⟩
  · rw [← map_mul, hi, e.symm_apply_apply]
  · rw [← map_mul, hj, e.symm_apply_apply]
  · apply e.injective
    simp only [map_mul, e.apply_symm_apply, ← hi, ← mul_assoc, hij]

end TopComb.BorelSmith
