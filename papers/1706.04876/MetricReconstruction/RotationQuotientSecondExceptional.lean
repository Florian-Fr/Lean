module

public import MetricReconstruction.RotationQuotientSecondCoefficients
public import Mathlib.RingTheory.QuotSMulTop

import all MetricReconstruction.RotationQuotientSecondCoefficients  -- reuse the coefficient isomorphisms
import MetricReconstruction.RotationQuotientCodimensionThreeExact
import MetricReconstruction.RotationQuotientThreeThirdHomology
import MetricReconstruction.RotationQuotientCoverChains
import MetricReconstruction.RotationQuotientIntegralCohomology
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

public section

/-!
# Second homology with arbitrary coefficients in dimensions three to five

Poincaré duality reduces the computation to the cohomology universal coefficient
sequence. In dimensions four and five the relevant extension group is
computed using the free presentation of the cyclic group of order three.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian Limits TauCeti
open scoped Pointwise

namespace MetricReconstruction

open RegularFrame

attribute [local instance 1100] Ext.instModule Prod.instModule

private def extZModThreeEquiv (A : Type) [AddCommGroup A] [Module ℤ A] :
    Ext (ModuleCat.of ℤ (ZMod 3)) (ModuleCat.of ℤ A) 1 ≃+ QuotSMulTop (3 : ℤ) A := by
  -- Use the scalar action from the given module structure throughout.
  letI : DistribMulAction ℤ A := (‹Module ℤ A›).toDistribMulAction
  letI : SMul ℤ A := (‹DistribMulAction ℤ A›).toDistribSMul.toSMulZeroClass.toSMul
  letI : SMulCommClass ℤ ℤ A :=
    @smulCommClass_self ℤ A _ (‹DistribMulAction ℤ A›).toMulAction
  let M := ModuleCat.of ℤ A
  let S := modCoefficients 3
  let hS := modCoefficients_shortExact 3 (by decide)
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let e : Ext S.X₁ M 0 ≃ₗ[ℤ] A := (Ext.linearEquiv₀ (R := ℤ)).trans
    (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ A))
  let d : A →ₗ[ℤ] Ext S.X₃ M 1 :=
    (Ext.precompOfLinear hS.extClass ℤ M (by decide : 1 + 0 = 1)).comp e.symm.toLinearMap
  have hds : Function.Surjective d := by
    intro x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS M x
      (Ext.eq_zero_of_projective (P := Z) _) (by decide : 1 + 0 = 1)
    exact ⟨e y, by simpa [d] using hy⟩
  have step (f : Z ⟶ M) :
      e ((Ext.mk₀ S.f).comp (Ext.mk₀ f) (zero_add 0)) = (3 : ℤ) • f 1 := by
    rw [Ext.mk₀_comp_mk₀]
    change (Ext.linearEquiv₀ (R := ℤ) (Ext.mk₀ (S.f ≫ f))) 1 = _
    rw [show Ext.mk₀ (S.f ≫ f) = (Ext.linearEquiv₀ (R := ℤ)).symm (S.f ≫ f) by rfl,
      LinearEquiv.apply_symm_apply]
    change f ((3 : ℤ) • (1 : ℤ)) = _
    exact map_smul f.hom (3 : ℤ) (1 : ℤ)
  have hdker : LinearMap.ker d = (3 : ℤ) • (⊤ : Submodule ℤ A) := by
    ext m
    rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hm
      obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ hS M (e.symm m)
        (by decide : 1 + 0 = 1) (show d m = 0 from hm)
      obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective a
      refine ⟨f 1, Submodule.mem_top, ?_⟩
      rw [← step f]
      change e ((Ext.mk₀ (modCoefficients 3).f).comp (Ext.addEquiv₀.symm f) _) = m
      rw [ha, e.apply_symm_apply]
    · rintro ⟨m', -, rfl⟩
      let f : Z ⟶ M := ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf ℤ ℤ A).symm m')
      have hf : f 1 = m' := (LinearMap.ringLmapEquivSelf ℤ ℤ A).apply_symm_apply m'
      rw [← hf, ← step f]
      change hS.extClass.comp (e.symm (e ((Ext.mk₀ S.f).comp (Ext.mk₀ f) (zero_add 0))))
        (by decide : 1 + 0 = 1) = 0
      rw [e.symm_apply_apply, hS.extClass_comp_assoc]
  have hadd : d.toAddMonoidHom.ker = ((3 : ℤ) • (⊤ : Submodule ℤ A)).toAddSubgroup :=
    congrArg Submodule.toAddSubgroup hdker
  exact ((QuotientAddGroup.quotientAddEquivOfEq hadd.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective d.toAddMonoidHom hds)).symm

private def extIntegralProdZModThreeEquiv (M : ModuleCat.{0} ℤ) :
    Ext (ModuleCat.of ℤ (ℤ × ZMod 3)) M 1 ≃+ QuotSMulTop (3 : ℤ) M := by
  let A := ModuleCat.of ℤ (ZMod 3)
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let e := (((linearExtFunctor ℤ (ModuleCat.{0} ℤ) 1).mapIso
    (ModuleCat.biprodIsoProd Z A).op).app M).toLinearEquiv.toAddEquiv
  let : Unique (Ext Z M 1) :=
    ⟨⟨0⟩, fun x => Ext.eq_zero_of_projective x⟩
  exact e.trans (Ext.biprodAddEquiv.trans (AddEquiv.uniqueProd.trans (extZModThreeEquiv M)))

/-- The second homology of the four-simplex rotation quotient vanishes with
every abelian coefficient group. -/
theorem isZero_rotationQuotientThreeSecondHomology_coefficients (M : ModuleCat.{0} ℤ) :
    IsZero ((TopCat.toSSet.obj (TopCat.of (SimplexRotationQuotient 3))).homology M 2) := by
  let eZ := coeffIso 3 3 ≪≫ rotationQuotientThreeThirdHomologyLinearEquiv.toModuleIso
  let : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj U).obj (X 3)) :=
    Projective.of_iso eZ.symm inferInstance
  have hz := (isZero_rotationQuotientCodimensionTwoHomology 3 le_rfl).of_iso (coeffIso 3 4)
  let pd := (rotationQuotientPoincareDualityIso 3 le_rfl M 4 2 (by decide)).symm
  exact ((X 3).isZero_singularCohomology_succ_of_projective_homology U M 3 hz).of_iso
    (pd ≪≫ changeLinear 3 4 M)

/-- The fourth homology of the four-simplex rotation quotient vanishes with
every abelian coefficient group. -/
theorem isZero_rotationQuotientThreeFourthHomology_coefficients (M : ModuleCat.{0} ℤ) :
    IsZero ((TopCat.toSSet.obj (TopCat.of (SimplexRotationQuotient 3))).homology M 4) := by
  let : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj U).obj (X 3)) :=
    ((isZero_rotationQuotientFirstHomology 3 le_rfl).of_iso (coeffIso 3 1)).projective
  have hz := isZero_rotationQuotientThreeHomology_two.of_iso (coeffIso 3 2)
  let pd := (rotationQuotientPoincareDualityIso 3 le_rfl M 2 4 (by decide)).symm
  exact ((X 3).isZero_singularCohomology_succ_of_projective_homology U M 1 hz).of_iso
    (pd ≪≫ changeLinear 3 2 M)

/-- For sphere dimensions four and five, the second homology with
coefficients in `M` is the quotient of `M` by the image of multiplication by three. -/
theorem rotationQuotientSecondHomology_equiv_quotSMulTopThree (n : ℕ) (hn : n = 4 ∨ n = 5)
    (M : ModuleCat.{0} ℤ) : Nonempty
    (↥((TopCat.toSSet.obj (TopCat.of (SimplexRotationQuotient n))).homology M 2)
      ≃+ QuotSMulTop (3 : ℤ) M) := by
  let d := (n + 1).choose 2
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  let k := d - 3
  let pd := ((rotationQuotientPoincareDualityIso n (by omega) M (k + 1) 2
    (by omega)).symm ≪≫ changeLinear n (k + 1) M).toLinearEquiv.toAddEquiv
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  have hz := isZero_rotationQuotientCodimensionTwoHomology n (by omega)
  rw [show (n + 1).choose 2 - 2 = k + 1 by omega] at hz
  have hzU := hz.of_iso (coeffIso n (k + 1))
  obtain ⟨e⟩ := rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree n hn
  let eExt := (((linearExtFunctor ℤ (ModuleCat.{0} ℤ) 1).mapIso
    (coeffIso n k ≪≫ e.toModuleIso).op.symm).app M).toLinearEquiv.toAddEquiv
  let eUCT := LinearEquiv.ofBijective ((X n).singularExtToCohomology U M k)
    ⟨(X n).singularExtToCohomology_injective U M k,
      fun x => ((X n).exact_singularExtToCohomology_singularKronecker U M k x).mp
        (hzU.eq_of_src _ _)⟩
  exact ⟨pd.trans (eUCT.symm.toAddEquiv.trans
    (eExt.trans (extIntegralProdZModThreeEquiv M)))⟩

end MetricReconstruction
