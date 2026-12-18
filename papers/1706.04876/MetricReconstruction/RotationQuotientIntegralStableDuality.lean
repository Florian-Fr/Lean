module

public import MetricReconstruction.RotationQuotientIntegralStable
public import MetricReconstruction.RotationQuotientPoincareDuality
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

public section

/-!
# Integral codimension-four homology of the rotation quotient

The degree-four universal coefficient sequence identifies cohomology with the
first extension group of the torsion subgroup of third homology. Poincaré
duality gives the same description in codimension four.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian Limits Metric TauCeti TopComb
  TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev ZUnit := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- The first integral extension group of third homology torsion. -/
abbrev rotationQuotientThirdTorsionExt (n : ℕ) :=
  Ext.{0} (ModuleCat.of ℤ (Submodule.torsion ℤ (rotationQuotientThirdHomology n)))
    (ModuleCat.of ℤ ℤ) 1

private theorem subsingleton_hom_rotationQuotientFourth (n : ℕ) (hn : 4 ≤ n) :
    Subsingleton (rotationQuotientFourthHomology n ⟶ Z) := by
  apply subsingleton_of_forall_eq 0
  intro f
  apply ModuleCat.hom_ext
  ext x
  change f x = 0
  have h := ConcreteCategory.congr_hom
    (factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero n hn) x
  change (n + 2).factorial • x = 0 at h
  have hz : (n + 2).factorial • f.hom x = 0 := by rw [← map_nsmul, h, map_zero]
  exact nsmul_right_injective (Nat.factorial_ne_zero _) (hz.trans (nsmul_zero _).symm)

set_option maxHeartbeats 400000 in
/-- In sphere dimensions at least four, the fourth integral cohomology of the rotation quotient
is the first extension group of its third integral homology torsion. -/
def rotationQuotientFourthCohomologyEquivThirdTorsionExt (n : ℕ) (hn : 4 ≤ n) :
    (TopCat.of (SimplexRotationQuotient n)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) 4 ≃+
      rotationQuotientThirdTorsionExt n := by
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let X := TopCat.of (SimplexRotationQuotient n)
  let T := ModuleCat.of ℤ (Submodule.torsion ℤ (rotationQuotientThirdHomology n))
  let eR : ZUnit ≅ Z := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  let e₄ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj ZUnit).obj X ≅
      rotationQuotientFourthHomology n :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).mapIso eR).app X)
  let e₃ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj ZUnit).obj X ≅
      rotationQuotientThirdHomology n :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).mapIso eR).app X)
  let homEquiv := Linear.homCongr ℤ e₄ (Iso.refl Z)
  letI : Subsingleton (rotationQuotientFourthHomology n ⟶ Z) :=
    subsingleton_hom_rotationQuotientFourth n hn
  let f := X.singularExtToCohomology ZUnit Z 3
  have hf : Function.Bijective f := by
    refine ⟨X.singularExtToCohomology_injective ZUnit Z 3, fun a => ?_⟩
    apply (X.exact_singularExtToCohomology_singularKronecker ZUnit Z 3 a).mp
    exact homEquiv.injective (Subsingleton.elim _ _)
  let fromCohomology := (AddEquiv.ofBijective f.toAddMonoidHom hf).symm
  let toProd := (rotationQuotientThirdHomology_prod_torsion n hn).some
  let e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj ZUnit).obj X ≅ Z ⊞ T :=
    e₃ ≪≫ toProd.toModuleIso ≪≫ (ModuleCat.biprodIsoProd Z T).symm
  let eExt := (((linearExtFunctor ℤ (ModuleCat.{0} ℤ) 1).mapIso e.op.symm).app Z).toLinearEquiv
  let proj : Ext Z Z 1 × Ext T Z 1 ≃+ Ext T Z 1 :=
    { toFun := Prod.snd
      invFun := fun y => (0, y)
      left_inv := fun a => Prod.ext (Ext.eq_zero_of_projective a.1).symm rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact fromCohomology.trans (eExt.toAddEquiv.trans (Ext.biprodAddEquiv.trans proj))

/-- Codimension-four integral homology of the simplex rotation quotient. -/
abbrev rotationQuotientCodimensionFourHomology (n : ℕ) :=
  ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology ((n + 1).choose 2 - 4)

/-- Poincaré duality identifies codimension-four integral homology of the rotation quotient
with the first extension group of third homology torsion. -/
def rotationQuotientCodimensionFourHomologyEquivThirdTorsionExt (n : ℕ) (hn : 4 ≤ n) :
    rotationQuotientCodimensionFourHomology n ≃+ rotationQuotientThirdTorsionExt n := by
  let d := (n + 1).choose 2
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  let e := (rotationQuotientPoincareDualityIso n (by omega) Z 4 (d - 4) (by omega)).symm
  exact e.toLinearEquiv.toAddEquiv.trans (rotationQuotientFourthCohomologyEquivThirdTorsionExt n hn)

private theorem factorial_nsmul_rotationQuotientThirdTorsionExt_eq_zero
    (n : ℕ) (hn : 4 ≤ n) (x : rotationQuotientThirdTorsionExt n) :
    (n + 2).factorial • x = 0 := by
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let : Module ℤ (rotationQuotientThirdTorsionExt n) := Ext.instModule
  let A := rotationQuotientThirdHomology n
  let T := Submodule.torsion ℤ A
  let m := (n + 2).factorial
  have hAnn : (m : ℤ) ∈ Module.annihilator ℤ T := by
    apply Module.mem_annihilator.mpr
    intro t
    obtain ⟨r, hz⟩ := (Submodule.mem_torsion_iff (R := ℤ) t.val).mp t.property
    have ht : IsOfFinAddOrder t.val := isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp r.property,
        (int_smul_eq_zsmul A.isModule (r : ℤ) t.val).symm.trans hz⟩
    apply Subtype.ext
    change (m : ℤ) • t.val = 0
    exact (natCast_zsmul (t.val : A) m).trans
      (factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology n hn t.val ht)
  exact (Nat.cast_smul_eq_nsmul ℤ m x).symm.trans
    (Ext.smul_eq_zero_of_mem_annihilator_left hAnn x)

/-- The degree of the Spin cover kills all of codimension-four integral homology of the
rotation quotient in sphere dimensions at least four. -/
theorem factorial_nsmul_id_rotationQuotientCodimensionFourHomology_eq_zero
    (n : ℕ) (hn : 4 ≤ n) :
    (n + 2).factorial • 𝟙 (rotationQuotientCodimensionFourHomology n) = 0 := by
  apply ModuleCat.hom_ext
  ext x
  let e := rotationQuotientCodimensionFourHomologyEquivThirdTorsionExt n hn
  apply e.injective
  change e ((n + 2).factorial • x) = e 0
  rw [map_nsmul, map_zero]
  exact factorial_nsmul_rotationQuotientThirdTorsionExt_eq_zero n hn (e x)

end MetricReconstruction
