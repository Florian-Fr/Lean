module

public import MetricReconstruction.RotationQuotientGroupHomology

import MetricReconstruction.QuaternionSpaceFormSecondHomology
import Mathlib.GroupTheory.Perm.ViaEmbedding
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

public section

/-!
# Cyclic subgroups of the binary simplex rotation group

The even permutation `(0123)(45)` has order four, and its square is a double transposition.
Consequently every Spin lift has order eight.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits TauCeti
open Equiv.Perm

namespace MetricReconstruction

open RegularFrame

private def sixVertex {n : ℕ} (hn : 4 ≤ n) : Fin 6 ↪ Vertices n :=
  Fin.castLEEmb (by omega)

private def extendSix {n : ℕ} (hn : 4 ≤ n) :
    alternatingGroup (Fin 6) →* alternatingGroup (Vertices n) :=
  MonoidHom.codRestrict
    ((Equiv.Perm.viaEmbeddingHom (sixVertex hn)).comp (alternatingGroup (Fin 6)).subtype)
    (alternatingGroup (Vertices n)) (by
      intro σ
      rw [Equiv.Perm.mem_alternatingGroup]
      change sign (σ.val.viaEmbedding (sixVertex hn)) = 1
      unfold Equiv.Perm.viaEmbedding
      rw [sign_extendDomain]
      exact σ.property)

private theorem viaEmbedding_swap {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (a b : α) :
    Equiv.Perm.viaEmbeddingHom e (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext y
  change (Equiv.swap a b).viaEmbedding e y = Equiv.swap (e a) (e b) y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [Equiv.Perm.viaEmbedding_apply]
    simp only [Equiv.swap_apply_def, e.injective.eq_iff]
    split_ifs <;> rfl
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hy]
    exact (Equiv.swap_apply_of_ne_of_ne (fun h => hy ⟨a, h.symm⟩)
      (fun h => hy ⟨b, h.symm⟩)).symm

private theorem extendSix_doubleSwap {n : ℕ} (hn : 4 ≤ n) {a b c d : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d) :
    extendSix hn (doubleSwap (n := 4) hab hcd) =
      doubleSwap (n := n) ((sixVertex hn).injective.ne hab) ((sixVertex hn).injective.ne hcd) := by
  let e := sixVertex hn
  apply Subtype.ext
  change Equiv.Perm.viaEmbeddingHom e (Equiv.swap a b * Equiv.swap c d) =
    Equiv.swap (e a) (e b) * Equiv.swap (e c) (e d)
  rw [map_mul, viaEmbedding_swap, viaEmbedding_swap]

private def fourAndTwo : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5, by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide⟩

private theorem fourAndTwo_sq :
    fourAndTwo ^ 2 = doubleSwap (n := 4) (a := 0) (b := 2) (c := 1) (d := 3)
      (by decide) (by decide) := by
  apply Subtype.ext
  change (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5) ^ 2 =
    Equiv.swap 0 2 * Equiv.swap 1 3
  decide

private def reverseFour : alternatingGroup (Fin 6) :=
  doubleSwap (n := 4) (a := 1) (b := 3) (c := 4) (d := 5) (by decide) (by decide)

private theorem reverseFour_mul_fourAndTwo :
    reverseFour * fourAndTwo =
      doubleSwap (n := 4) (a := 0) (b := 3) (c := 1) (d := 2) (by decide) (by decide) := by
  apply Subtype.ext
  change (Equiv.swap (1 : Fin 6) 3 * Equiv.swap 4 5) *
      (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5) =
    Equiv.swap 0 3 * Equiv.swap 1 2
  decide

private theorem exists_binaryQuaternionGenerators (n : ℕ) (hn : 4 ≤ n) [NeZero (n + 1)] :
    ∃ a b : SpinSimplexGroup n, orderOf a = 8 ∧ b ^ 2 = a ^ 4 ∧ a * b = b * a⁻¹ := by
  let : Nontrivial (Fin (n + 1) → ℝ) := inferInstance
  let A := extendSix hn fourAndTwo
  obtain ⟨a, ha⟩ := spinSimplexProjection_surjective n
    (⟨alternatingRotation n A, ⟨A, rfl⟩⟩ : simplexRotationGroup n)
  have ha' : spinProjection n a.val = alternatingRotation n A := congrArg Subtype.val ha
  let e := sixVertex hn
  have ha₂ : spinProjection n (a ^ 2).val =
      alternatingRotation n (doubleSwap (n := n) (a := e 0) (b := e 2) (c := e 1) (d := e 3)
        (e.injective.ne (by decide)) (e.injective.ne (by decide))) := by
    change spinProjection n (a.val ^ 2) = _
    rw [map_pow, ha', ← map_pow]
    apply congrArg (alternatingRotation n)
    change (extendSix hn fourAndTwo) ^ 2 = _
    rw [← map_pow, fourAndTwo_sq, extendSix_doubleSwap]
  have ha₄ : a ^ 4 = spinSimplexNegOne n := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    exact spinSimplex_sq_of_projection_doubleSwap _ _
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (a ^ 2) ha₂
  have ha₈ : a ^ 8 = 1 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, ha₄, spinSimplexNegOne_sq]
  let : Fact (Nat.Prime (2 : ℕ)) := ⟨by decide⟩
  have horder : orderOf a = 8 := orderOf_eq_prime_pow (p := 2) (n := 2)
    (ha₄ ▸ spinSimplexNegOne_ne_one n) ha₈
  let B := extendSix hn reverseFour
  obtain ⟨b, hb⟩ := spinSimplexProjection_surjective n
    (⟨alternatingRotation n B, ⟨B, rfl⟩⟩ : simplexRotationGroup n)
  have hb' : spinProjection n b.val = alternatingRotation n B := congrArg Subtype.val hb
  have hbsq : b ^ 2 = spinSimplexNegOne n := by
    apply spinSimplex_sq_of_projection_doubleSwap (a := e 1) (b := e 3) (c := e 4) (d := e 5)
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
    rw [hb']
    exact congrArg (alternatingRotation n) (extendSix_doubleSwap hn (by decide) (by decide))
  have hbasq : (b * a) ^ 2 = spinSimplexNegOne n := by
    apply spinSimplex_sq_of_projection_doubleSwap (a := e 0) (b := e 3) (c := e 1) (d := e 2)
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
    change spinProjection n (b.val * a.val) = _
    rw [map_mul, hb', ha', ← map_mul]
    apply congrArg (alternatingRotation n)
    change extendSix hn reverseFour * extendSix hn fourAndTwo = _
    rw [← map_mul, reverseFour_mul_fourAndTwo, extendSix_doubleSwap]
  refine ⟨a, b, horder, hbsq.trans ha₄.symm, ?_⟩
  apply mul_left_cancel (a := b)
  apply mul_right_cancel (b := a)
  simpa only [pow_two, mul_assoc, inv_mul_cancel, mul_one] using hbasq.trans hbsq.symm

/-- The binary simplex group in dimensions at least four contains a Spin lift of order eight. -/
theorem exists_orderOf_eight_spinSimplexGroup (n : ℕ) (hn : 4 ≤ n) [NeZero (n + 1)] :
    ∃ a : SpinSimplexGroup n, orderOf a = 8 := by
  obtain ⟨a, _, ha, _, _⟩ := exists_binaryQuaternionGenerators n hn
  exact ⟨a, ha⟩

private theorem exists_injective_dicyclicFourHom {G : Type} [Group G] (a b : G)
    (ha : orderOf a = 8) (hb : b ^ 2 = a ^ 4) (hab : a * b = b * a⁻¹) :
    ∃ f : QuaternionGroup 4 →* G, Function.Injective f := by
  let A := Subgroup.zpowers a
  let a₀ : A := ⟨a, Subgroup.mem_zpowers a⟩
  have hg (x : A) : x ∈ Subgroup.zpowers a₀ := by
    obtain ⟨k, hk⟩ := x.property
    exact ⟨k, Subtype.ext hk⟩
  have hcard : Nat.card A = 8 := (Nat.card_zpowers a).trans ha
  let e : Multiplicative (ZMod 8) ≃* A := zmodMulEquivOfGenerator hg hcard
  let k : Multiplicative (ZMod 8) →* G := A.subtype.comp e.toMonoidHom
  let κ (i : ZMod 8) : G := k (Multiplicative.ofAdd i)
  have hzero : κ 0 = 1 := k.map_one
  have hadd (i j : ZMod 8) : κ (i + j) = κ i * κ j := k.map_mul _ _
  have hneg (i : ZMod 8) : κ (-i) = (κ i)⁻¹ := k.map_inv _
  have hfour : κ 4 = a ^ 4 := by
    have h : e (Multiplicative.ofAdd ((4 : ℤ) : ZMod 8)) = a₀ ^ (4 : ℤ) :=
      zmodMulEquivOfGenerator_apply_ofAdd_intCast hg hcard 4
    change (e (Multiplicative.ofAdd ((4 : ℤ) : ZMod 8))).val = a ^ 4
    rw [h]
    exact (Subgroup.coe_zpow A a₀ 4).trans (zpow_ofNat a 4)
  have hconj : MulAut.conj b⁻¹ a = a⁻¹ := by
    change b⁻¹ * a * (b⁻¹)⁻¹ = a⁻¹
    rw [inv_inv, mul_assoc, hab, ← mul_assoc, inv_mul_cancel, one_mul]
  have hκ (i : ZMod 8) : κ i * b = b * (κ i)⁻¹ := by
    have hi : κ i ∈ A := (e (Multiplicative.ofAdd i)).property
    obtain ⟨r, hr⟩ := hi
    have h : MulAut.conj b⁻¹ (κ i) = (κ i)⁻¹ := by
      rw [← hr, map_zpow, hconj, inv_zpow]
    change b⁻¹ * κ i * (b⁻¹)⁻¹ = (κ i)⁻¹ at h
    rw [inv_inv] at h
    calc
      κ i * b = b * (b⁻¹ * κ i * b) := by group
      _ = _ := congrArg (b * ·) h
  let φ : QuaternionGroup 4 → G
    | .a i => κ i
    | .xa i => b * κ i
  let f : QuaternionGroup 4 →* G :=
    { toFun := φ
      map_one' := hzero
      map_mul' := by
        intro x y
        rcases x with i | i <;> rcases y with j | j
        · exact hadd i j
        · symm
          change κ i * (b * κ j) = b * κ (j - i)
          rw [← mul_assoc, hκ, mul_assoc, ← hneg, ← hadd]
          congr 1
          abel_nf
        · change b * κ (i + j) = (b * κ i) * κ j
          rw [hadd, mul_assoc]
        · change κ (4 + j - i) = (b * κ i) * (b * κ j)
          calc
            κ (4 + j - i) = (b * b) * ((κ i)⁻¹ * κ j) := by
              rw [← pow_two, hb, ← hfour, ← hneg, ← hadd, ← hadd]
              congr 1
              abel_nf
            _ = b * (b * (κ i)⁻¹) * κ j := by group
            _ = (b * κ i) * (b * κ j) := by
              rw [← hκ]
              group }
  refine ⟨f, (injective_iff_map_eq_one f).mpr fun x hx => ?_⟩
  cases x with
  | a i =>
    have hi : κ i = 1 := hx
    have hk : Function.Injective k := A.subtype_injective.comp e.injective
    have hi' : Multiplicative.ofAdd i = Multiplicative.ofAdd 0 := hk (hi.trans hzero.symm)
    rw [show i = 0 from hi', QuaternionGroup.a_zero]
  | xa i =>
    have hi : b * κ i = 1 := hx
    have hb' : b = (κ i)⁻¹ := eq_inv_of_mul_eq_one_left hi
    have hmem : b ∈ A := hb'.symm ▸ A.inv_mem (e (Multiplicative.ofAdd i)).property
    obtain ⟨j, hj⟩ := hmem
    have hcomm : Commute a b := hj ▸ (Commute.refl a).zpow_right j
    have hs : a = a⁻¹ := mul_left_cancel (hcomm.eq.symm.trans hab)
    have ha₂ : a ^ 2 = 1 := by
      calc
        a ^ 2 = a⁻¹ * a := (pow_two _).trans (congrArg (· * a) hs)
        _ = 1 := inv_mul_cancel a
    exact (pow_ne_one_of_lt_orderOf (by decide : (2 : ℕ) ≠ 0)
      (by rw [ha]; decide) ha₂).elim

/-- Every binary simplex group in dimensions at least four contains a dicyclic subgroup of order
sixteen generated by Spin lifts of `(0123)(45)` and `(13)(45)`. -/
theorem exists_quaternionGroupFour_embedding_binarySimplex (n : ℕ) (hn : 4 ≤ n)
    [NeZero (n + 1)] :
    ∃ f : QuaternionGroup 4 →* (SpinSimplexGroup n).op, Function.Injective f := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_binaryQuaternionGenerators n hn
  obtain ⟨f, hf⟩ := exists_injective_dicyclicFourHom a b ha hb hab
  let e := (MulEquiv.inv' (SpinSimplexGroup n)).trans (SpinSimplexGroup n).mopMulEquivOp
  exact ⟨e.toMonoidHom.comp f, e.injective.comp hf⟩

/-- The index of the order-eight subgroup annihilates second integral homology. -/
theorem div_eight_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero
    (n : ℕ) (hn : 4 ≤ n) :
    ((n + 2).factorial / 8) •
      𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0 := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := Set.finite_coe_iff.mpr (finite_spinSimplexGroup n)
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  obtain ⟨a, ha⟩ := exists_orderOf_eight_spinSimplexGroup n hn
  let e := (MulEquiv.inv' (SpinSimplexGroup n)).trans (SpinSimplexGroup n).mopMulEquivOp
  let g : G := e a
  have hg : orderOf g = 8 := (e.orderOf_eq a).trans ha
  let S := Subgroup.zpowers g
  have hS : S.index * 8 = (n + 2).factorial := by
    rw [← hg, ← Nat.card_zpowers g, Subgroup.index_mul_card, card_binarySimplexGroup]
  have hi : S.index = (n + 2).factorial / 8 := by
    rw [← hS, Nat.mul_div_cancel _ (by decide)]
  rw [← hi]
  exact index_nsmul_id_rotationQuotientSecondHomology_eq_zero n (by omega) S
    (Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even (G := S) 2 (by decide))

/-- Multiplication by six annihilates the second integral homology for (n=4). -/
theorem nsmul6_id_rotationQuotientFourSecondHomology_eq_zero :
    (6 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 2) = 0 :=
  gcd_nsmul_id_eq_zero nsmul24_id_rotationQuotientFourSecondHomology_eq_zero
    (div_eight_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 4 le_rfl)

/-- Multiplication by six annihilates the second integral homology for (n=5). -/
theorem nsmul6_id_rotationQuotientFiveSecondHomology_eq_zero :
    (6 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 5))).homology 2) = 0 :=
  gcd_nsmul_id_eq_zero nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero
    (div_eight_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 5 (by decide))

/-- The index of the dicyclic subgroup of order sixteen annihilates second integral homology. -/
theorem div_sixteen_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero
    (n : ℕ) (hn : 4 ≤ n) :
    ((n + 2).factorial / 16) •
      𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0 := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨f, hf⟩ := exists_quaternionGroupFour_embedding_binarySimplex n hn
  let S := f.range
  let e := MonoidHom.ofInjective hf
  have hS : Nat.card S = 16 := by
    rw [Nat.card_congr e.toEquiv.symm, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hindex : S.index * 16 = (n + 2).factorial := by
    rw [← hS, Subgroup.index_mul_card, card_binarySimplexGroup]
  have hi : S.index = (n + 2).factorial / 16 := by
    rw [← hindex, Nat.mul_div_cancel _ (by decide)]
  rw [← hi]
  let : Subsingleton (groupHomology (Rep.trivial ℤ (QuaternionGroup 4) ℤ) 2) :=
    subsingleton_quaternionGroupFour_groupHomology_two
  exact index_nsmul_id_rotationQuotientSecondHomology_eq_zero n (by omega) S
    e.symm.subsingleton_groupHomology

/-- Multiplication by three annihilates the second integral homology for (n=4). -/
theorem nsmul3_id_rotationQuotientFourSecondHomology_eq_zero :
    (3 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 2) = 0 :=
  gcd_nsmul_id_eq_zero nsmul24_id_rotationQuotientFourSecondHomology_eq_zero
    (div_sixteen_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 4 le_rfl)

/-- Multiplication by three annihilates the second integral homology for (n=5). -/
theorem nsmul3_id_rotationQuotientFiveSecondHomology_eq_zero :
    (3 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 5))).homology 2) = 0 :=
  gcd_nsmul_id_eq_zero nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero
    (div_sixteen_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 5 (by decide))

end MetricReconstruction
