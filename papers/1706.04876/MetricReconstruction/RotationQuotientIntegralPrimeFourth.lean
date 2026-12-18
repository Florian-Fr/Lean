module

public import MetricReconstruction.RotationQuotientIntegralStable
public import MetricReconstruction.RotationQuotientIntegralPrimeChains
public import MetricReconstruction.RotationQuotientBinarySylow

import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution

import TauCeti.AlgebraicTopology.Singular.Reduced

public section

/-!
# Fourth integral homology of the rotation quotients

The equivariant chains of the Spin covering identify fourth integral homology
with fourth group homology of the binary simplex group. Transfer to cyclic
subgroups then bounds the exponent.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits TauCeti TopComb
  TopComb.Discontinuity
namespace MetricReconstruction

open RegularFrame

/-- Fourth integral homology of the simplex rotation quotient equals fourth integral
group homology of the binary simplex deck group. -/
def rotationQuotientFourthHomologyIsoBinaryGroup (n : ℕ) (hn : 4 ≤ n) :
    rotationQuotientFourthHomology n ≅
      groupHomology (Rep.trivial ℤ (SpinSimplexGroup n).op ℤ) 4 := by
  classical
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let Spin := realCliffordSpinGroupZero (n + 1)
  let G := (SpinSimplexGroup n).op
  let E := TopCat.of Spin
  let X := TopCat.of (SimplexRotationQuotient n)
  let e := (MulEquiv.inv' (SpinSimplexGroup n)).trans (SpinSimplexGroup n).mopMulEquivOp
  let : Subsingleton (Group.Abelianization (SpinSimplexGroup n)) := by
    unfold Group.Abelianization
    rw [commutator_spinSimplexGroup n (by omega)]
    exact QuotientGroup.subsingleton_quotient_top
  let : Subsingleton (Group.Abelianization G) := e.abelianizationCongr.symm.injective.subsingleton
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Fintype G := by
    have : Finite G := Finite.of_equiv (SpinSimplexGroup n) e.toEquiv
    exact Fintype.ofFinite G
  let q : E ⟶ X := TopCat.ofHom
    ⟨(QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n,
      continuous_quotient_mk'.comp (spinProjection n).continuous⟩
  let hq : IsQuotientCoveringMap q G := spinSimplexQuotientCovering n
  let := hq.toContinuousConstSMul
  let := hq.isCancelSMul
  let : SimplyConnectedSpace Spin := simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  let : PathConnectedSpace E := inferInstanceAs (PathConnectedSpace Spin)
  let C := singularChainsRep ℤ E G
  let F := forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)
  have hproj (i : ℕ) : Module.Projective (MonoidAlgebra ℤ G) (C.X i).ρ.asModule := by
    have h : Projective (C.X i) := inferInstanceAs (Projective ((singularChainsRep ℤ E G).X i))
    rwa [← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective] at h
  have hc := isTwoConnected_rotationSpin n (by omega)
  have h₁ : C.ExactAt 1 := exactAt_singularChainsRep_of_isZero E 1
    (hc.isZero_singularHomology ℤ (by decide) (by decide))
  have h₂ : C.ExactAt 2 := exactAt_singularChainsRep_of_isZero E 2
    (hc.isZero_singularHomology ℤ (by decide) le_rfl)
  have h₄ : C.ExactAt 4 := exactAt_singularChainsRep_of_isZero E 4
    (isZero_spinFourthIntegralHomology (n + 1) (by omega))
  let eRep (i : ℕ) (hi : ((singularChains ℤ).obj E).homology i ≅ ModuleCat.of ℤ ℤ) :
      C.homology i ≅ Rep.trivial ℤ G ℤ := by
    let top := C.homology i
    let : top.IsTrivial := isTrivial_homology_of_translations_homotopic E
      (fun g => ⟨spinDeckTranslationHomotopy n (by omega) g⟩) i
    let eModule : F.obj top ≅ ModuleCat.of ℤ ℤ := ((C.sc i).mapHomologyIso F).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ i).mapIso (singularChainsRepForget₂Iso ℤ E G) ≪≫ hi
    exact Rep.mkIso (Representation.Equiv.mk eModule.toLinearEquiv (fun g => by
      ext u
      change eModule.toLinearEquiv (top.ρ g u) = eModule.toLinearEquiv u
      exact congrArg eModule.toLinearEquiv (Representation.isTrivial_apply top.ρ g u)))
  let Z := ModuleCat.of ℤ ℤ
  let eH₀ : ((singularChains ℤ).obj E).homology 0 ≅ Z :=
    { hom := E.singularHomology₀ε Z
      inv := singularHomology₀Section Z (X := E) (1 : Spin)
      hom_inv_id := singularHomology₀ε_singularHomology₀Section Z (X := E) (1 : Spin)
      inv_hom_id := singularHomology₀Section_singularHomology₀ε Z (X := E) (1 : Spin) }
  let e₀ := eRep 0 eH₀
  let e₃ := eRep 3 (nonempty_spinThirdIntegralHomologyIso (n + 1) (by omega)).some
  exact ((HomologicalComplex.homologyFunctor _ _ 4).mapIso
    (coinvariantChainsIsoBase (k := ℤ) hq)).symm ≪≫
      coinvariantFourthHomologyIsoGroupHomology C hproj h₁ h₂ h₄ e₀ e₃

/-- The index of a cyclic subgroup of the binary simplex group annihilates
fourth integral homology of the rotation quotient. -/
theorem div_orderOf_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero (n : ℕ) (hn : 4 ≤ n)
    [NeZero (n + 1)] (g : (SpinSimplexGroup n).op) :
    ((n + 2).factorial / orderOf g) • 𝟙 (rotationQuotientFourthHomology n) = 0 := by
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  let S := Subgroup.zpowers g
  have hS : S.index * orderOf g = (n + 2).factorial := by
    rw [← Nat.card_zpowers g, Subgroup.index_mul_card, card_binarySimplexGroup]
  have hi : S.index = (n + 2).factorial / orderOf g := by
    rw [← hS, Nat.mul_div_cancel _ ((isOfFinOrder_of_finite g).orderOf_pos)]
  let M := Rep.trivial ℤ G ℤ
  have hM : Rep.res S.subtype M = Rep.trivial ℤ S ℤ := by
    simp only [M, Rep.res, Rep.trivial, Representation.trivial, MonoidHom.one_comp]
  have h : Subsingleton (groupHomology (Rep.res S.subtype M) 4) := hM.symm ▸
    (Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even (G := S) 4 (by decide))
  let e := (rotationQuotientFourthHomologyIsoBinaryGroup n hn).toLinearEquiv
  rw [← hi]
  ext x
  change S.index • x = 0
  apply e.injective
  rw [map_nsmul, map_zero]
  exact TauCeti.groupHomology.index_nsmul_eq_zero_of_transfer_eq_zero (h.allEq _ _)

/-- Dividing the binary simplex group order by any prime divisor still gives
an annihilator of fourth integral homology. -/
theorem div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero
    (n p : ℕ) (hn : 4 ≤ n) (hp : p.Prime) (hd : p ∣ (n + 2).factorial) :
    ((n + 2).factorial / p) • 𝟙 (rotationQuotientFourthHomology n) = 0 := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let : Fact p.Prime := ⟨hp⟩
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p
    (by rwa [card_binarySimplexGroup])
  rw [← hg]
  exact div_orderOf_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero n hn g

/-- A prime appearing only once in the binary simplex group order acts injectively
on the quotient's fourth integral homology. -/
theorem injective_prime_nsmul_rotationQuotientFourthHomology_of_not_sq_dvd
    (n p : ℕ) (hn : 4 ≤ n) (hp : p.Prime) (hd : p ∣ (n + 2).factorial)
    (hnd : ¬ p ^ 2 ∣ (n + 2).factorial) :
    Function.Injective (fun x : rotationQuotientFourthHomology n => p • x) := by
  have he := div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero n p hn hp hd
  have heq : (n + 2).factorial = ((n + 2).factorial / p) * p := (Nat.div_mul_cancel hd).symm
  have hc : p.Coprime ((n + 2).factorial / p) := hp.coprime_iff_not_dvd.mpr (fun h => hnd (by
    obtain ⟨m, hm⟩ := h
    rw [heq, hm, pow_two]
    exact ⟨m, by ac_rfl⟩))
  intro x y hxy
  change p • x = p • y at hxy
  have hx : p • (x - y) = 0 := by rw [nsmul_sub, hxy, sub_self]
  have hy : ((n + 2).factorial / p) • (x - y) = 0 := ConcreteCategory.congr_hom he (x - y)
  have ho := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hx) (addOrderOf_dvd_of_nsmul_eq_zero hy)
  rw [hc.gcd_eq_one] at ho
  exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp ho))

/-- The index of the cyclic order-eight subgroup annihilates the fourth integral
homology in sphere dimensions at least four. -/
theorem div_eight_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero
    (n : ℕ) (hn : 4 ≤ n) :
    ((n + 2).factorial / 8) • 𝟙 (rotationQuotientFourthHomology n) = 0 := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨a, ha⟩ := exists_orderOf_eight_spinSimplexGroup n hn
  let e := (MulEquiv.inv' (SpinSimplexGroup n)).trans (SpinSimplexGroup n).mopMulEquivOp
  have h := div_orderOf_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero n hn (e a)
  rwa [(e.orderOf_eq a).trans ha] at h

/-- Multiplication by six annihilates fourth integral homology of the four-sphere
rotation quotient. -/
theorem nsmul6_id_rotationQuotientFourFourthHomology_eq_zero :
    (6 : ℕ) • 𝟙 (rotationQuotientFourthHomology 4) = 0 :=
  gcd_nsmul_id_eq_zero
    (gcd_nsmul_id_eq_zero
      (div_eight_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero 4 (by decide))
      (div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero 4 3
        (by decide) (by decide) (by decide)))
    (div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero 4 5
      (by decide) (by decide) (by decide))

/-- Multiplication by six annihilates fourth integral homology of the five-sphere
rotation quotient. -/
theorem nsmul6_id_rotationQuotientFiveFourthHomology_eq_zero :
    (6 : ℕ) • 𝟙 (rotationQuotientFourthHomology 5) = 0 :=
  gcd_nsmul_id_eq_zero
    (gcd_nsmul_id_eq_zero
      (gcd_nsmul_id_eq_zero
        (div_eight_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero 5 (by decide))
        (div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero 5 3
          (by decide) (by decide) (by decide)))
      (div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero 5 5
        (by decide) (by decide) (by decide)))
    (div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero 5 7
      (by decide) (by decide) (by decide))

end MetricReconstruction
