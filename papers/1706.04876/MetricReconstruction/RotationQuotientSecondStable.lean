module

public import MetricReconstruction.RotationQuotientGroupHomology

import MetricReconstruction.RotationQuotientDicyclicThreeSylow
import MetricReconstruction.RotationQuotientThreePrimary
import MetricReconstruction.QuaternionSpaceFormSecondHomology
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

public section

/-!
# Second integral homology of the six-sphere simplex rotation quotient

Transfers to small subgroups of the binary alternating group bound the second integral homology.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits CliffordAlgebra MonoidalCategory TauCeti
open scoped TensorProduct

namespace MetricReconstruction

open RegularFrame

/-- The second integral homology of the six-sphere rotation quotient is annihilated by 24. -/
theorem nsmul24_id_rotationQuotientSixSecondHomology_eq_zero :
    (24 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 6))).homology 2) = 0 :=
  gcd_nsmul_id_eq_zero
    (gcd_nsmul_id_eq_zero
      (gcd_nsmul_id_eq_zero
        (div_sixteen_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 6 (by decide))
        (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 6 3
          (by decide) (by decide) (by decide)))
      (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 6 5
        (by decide) (by decide) (by decide)))
    (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 6 7
      (by decide) (by decide) (by decide))

private theorem nsmul_groupHomologyOne_eq_zero_of_pow {G : Type} [Group G] (n : ℕ)
    (h : ∀ x : Group.Abelianization G, x ^ n = 1)
    (x : groupHomology (Rep.trivial ℤ G ℤ) 1) : n • x = 0 := by
  let e := (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv
  apply e.injective
  rw [map_nsmul, map_zero]
  exact h (e x).toMul

private theorem dicyclicThree_abelianization_pow_four (x : Group.Abelianization (QuaternionGroup 3)) :
    x ^ 4 = 1 := by
  let p := Group.Abelianization.of (G := QuaternionGroup 3)
  obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of (QuaternionGroup 3) x
  change p x ^ 4 = 1
  cases x with
  | xa i => rw [← map_pow, QuaternionGroup.xa_pow_four, map_one]
  | a i =>
    let a := QuaternionGroup.a (n := 3) i
    let b := QuaternionGroup.xa (n := 3) 0
    let an := QuaternionGroup.a (n := 3) (-i)
    have ha : a * b = b * an := by
      simp only [a, b, an, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        zero_sub, zero_add]
    have hn : p a * p an = 1 := by
      rw [← map_mul]
      simp only [a, an, QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero, map_one]
    have h := congrArg p ha
    rw [map_mul, map_mul, mul_comm (p a)] at h
    rw [show p an = p a from (mul_left_cancel h).symm, ← pow_two] at hn
    change p a ^ 4 = 1
    rw [show 4 = 2 * 2 by decide, pow_mul, hn, one_pow]

private theorem cyclicThree_abelianization_pow_three
    (x : Group.Abelianization (Multiplicative (ZMod 3))) : x ^ 3 = 1 := by
  obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of (Multiplicative (ZMod 3)) x
  rw [← map_pow, show x ^ 3 = 1 from by
    change (3 : ℕ) • x.toAdd = 0
    exact ZModModule.char_nsmul_eq_zero 3 x.toAdd, map_one]

private theorem subsingleton_groupHomologyTwo_dicyclicThreeProduct :
    Subsingleton
      (groupHomology (Rep.trivial ℤ (QuaternionGroup 3 × Multiplicative (ZMod 3)) ℤ) 2) := by
  let G := QuaternionGroup 3
  let C := Multiplicative (ZMod 3)
  let A : ModuleCat ℤ := groupHomology (Rep.trivial ℤ G ℤ) 1
  let B : ModuleCat ℤ := groupHomology (Rep.trivial ℤ C ℤ) 1
  have hG : IsZero (groupHomology (Rep.trivial ℤ G ℤ) 2) :=
    ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_quaternionGroup_groupHomology_two 3)
  have hC : IsZero (groupHomology (Rep.trivial ℤ C ℤ) 2) :=
    ModuleCat.isZero_iff_subsingleton.mpr
      (Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even 2 (by decide))
  have hT : IsZero ((tensoringLeft (ModuleCat ℤ)).obj A |>.obj B) := by
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (x ⊗ₜ[ℤ] y) = 0
    have h4 := nsmul_groupHomologyOne_eq_zero_of_pow 4 dicyclicThree_abelianization_pow_four x
    have h3 := nsmul_groupHomologyOne_eq_zero_of_pow 3 cyclicThree_abelianization_pow_three y
    let left : A →+ (A ⊗[ℤ] B) :=
      { toFun := fun u => u ⊗ₜ[ℤ] y
        map_zero' := by rw [TensorProduct.zero_tmul]
        map_add' := fun u v => TensorProduct.add_tmul u v y }
    let right : B →+ (A ⊗[ℤ] B) :=
      { toFun := fun v => x ⊗ₜ[ℤ] v
        map_zero' := by rw [TensorProduct.tmul_zero]
        map_add' := fun u v => TensorProduct.tmul_add x u v }
    have hx : (4 : ℕ) • (x ⊗ₜ[ℤ] y) = 0 := by
      change 4 • left x = 0
      rw [← map_nsmul, h4, map_zero]
    have hy : (3 : ℕ) • (x ⊗ₜ[ℤ] y) = 0 := by
      change 3 • right y = 0
      rw [← map_nsmul, h3, map_zero]
    rwa [show 4 = 3 + 1 by decide, add_nsmul, hy, zero_add, one_nsmul] at hx
  exact ModuleCat.subsingleton_of_isZero (hT.of_iso (groupHomologyTwoProductIso G C hG hC))

/-- The index of the subgroup of order 36 removes the three-primary torsion from the
second integral homology of the six-sphere rotation quotient. -/
theorem nsmul8_id_rotationQuotientSixSecondHomology_eq_zero :
    (8 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 6))).homology 2) = 0 := by
  obtain ⟨f, hf⟩ := exists_dicyclicThreeProduct_embedding_binarySimplexSix
  let S := f.range
  let e := MonoidHom.ofInjective hf
  have hS : Nat.card S = 36 := by
    rw [Nat.card_congr e.toEquiv.symm, Nat.card_prod, Nat.card_eq_fintype_card,
      QuaternionGroup.card, Nat.card_eq_fintype_card]
    rfl
  have hindex : S.index * 36 = (6 + 2).factorial := by
    rw [← hS, Subgroup.index_mul_card, card_binarySimplexGroup]
  have hi : S.index = (6 + 2).factorial / 36 := by
    rw [← hindex, Nat.mul_div_cancel _ (by decide)]
  let : Subsingleton (groupHomology
      (Rep.trivial ℤ (QuaternionGroup 3 × Multiplicative (ZMod 3)) ℤ) 2) :=
    subsingleton_groupHomologyTwo_dicyclicThreeProduct
  have h := index_nsmul_id_rotationQuotientSecondHomology_eq_zero 6 (by decide) S
    e.symm.subsingleton_groupHomology
  rw [hi] at h
  exact gcd_nsmul_id_eq_zero nsmul24_id_rotationQuotientSixSecondHomology_eq_zero h

end MetricReconstruction
