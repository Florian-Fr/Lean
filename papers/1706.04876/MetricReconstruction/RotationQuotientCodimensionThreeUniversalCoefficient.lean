module

public import MetricReconstruction.RotationQuotientPoincareDuality
public import MetricReconstruction.RotationQuotientSecondStable
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import MetricReconstruction.RotationQuotientBinarySylow
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

public section

/-!
# The torsion summand in codimension three

The orientation identifies homology in codimension three with third cohomology.
The integral universal coefficient sequence identifies the torsion via second homology.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian TauCeti

namespace MetricReconstruction

open RegularFrame

attribute [local instance 1100] Ext.instModule Prod.instModule

private abbrev Z := ModuleCat.of ℤ ℤ

private abbrev H (n j : ℕ) :=
  ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology j

set_option maxHeartbeats 400000 in
/-- Integral Poincaré duality and the universal coefficient equivalence split the
codimension-three homology into the extension term and the dual of third homology. -/
def rotationQuotientCodimensionThreeUniversalCoefficientEquiv (n : ℕ) (hn : 3 ≤ n) :
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology ((n + 1).choose 2 - 3) ≃+
      Ext (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) (ModuleCat.of ℤ ℤ) 1 ×
      (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 3 ⟶ ModuleCat.of ℤ ℤ) := by
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let X := TopCat.of (SimplexRotationQuotient n)
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let d := (n + 1).choose 2
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  let ePD := (rotationQuotientPoincareDualityIso n hn Z 3 (d - 3) (by omega)).symm.toLinearEquiv.toAddEquiv
  let eR : R ≅ Z := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  let e (j : ℕ) : ((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj R).obj X ≅ H n j :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).mapIso eR).app X)
  let eExt := (((linearExtFunctor ℤ (ModuleCat.{0} ℤ) 1).mapIso (e 2).op.symm).app Z).toLinearEquiv
  let eHom := Linear.homCongr ℤ (e 3) (Iso.refl Z)
  let eUCT := X.singularUniversalCoefficientEquiv R Z 2
  exact ePD.trans (eUCT.toAddEquiv.trans (eExt.toAddEquiv.prodCongr eHom.toAddEquiv))

private theorem nsmul_ext_eq_zero (n m : ℕ)
    (hm : ∀ x : H n 2, m • x = 0) (x : Ext (H n 2) Z 1) : m • x = 0 := by
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let : Module ℤ (Ext (H n 2) Z 1) := Ext.instModule
  have hAnn : (m : ℤ) ∈ Module.annihilator ℤ (H n 2) :=
    Module.mem_annihilator.mpr fun y => (Nat.cast_smul_eq_nsmul ℤ m y).trans (hm y)
  exact (Nat.cast_smul_eq_nsmul ℤ m x).symm.trans (Ext.smul_eq_zero_of_mem_annihilator_left hAnn x)

private theorem hom_eq_zero_of_isOfFinAddOrder (A : ModuleCat.{0} ℤ) (f : A ⟶ Z)
    (hf : IsOfFinAddOrder f) : f = 0 := by
  obtain ⟨m, hm, h⟩ := hf.exists_nsmul_eq_zero
  apply ModuleCat.hom_ext
  ext x
  have hx := congrArg (fun g : A ⟶ Z => g x) h
  change m • f x = (0 : ℤ) at hx
  exact nsmul_right_injective hm.ne' (hx.trans (nsmul_zero m).symm)

set_option maxHeartbeats 400000 in
/-- The entire torsion subgroup three degrees below the top is the first integral
extension group of second homology. -/
def rotationQuotientCodimensionThreeTorsionEquivExt (n : ℕ) (hn : 3 ≤ n) :
    AddCommGroup.torsion
      (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology ((n + 1).choose 2 - 3)) ≃+
        Ext (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) (ModuleCat.of ℤ ℤ) 1 := by
  let A := H n ((n + 1).choose 2 - 3)
  let B := Ext (H n 2) Z 1
  let C := H n 3 ⟶ Z
  let T := AddCommGroup.torsion A
  let e := rotationQuotientCodimensionThreeUniversalCoefficientEquiv n hn
  let f : T →+ B := (AddMonoidHom.fst B C).comp (e.toAddMonoidHom.comp T.subtype)
  have hC (x : T) : (e x.val).2 = 0 := by
    apply hom_eq_zero_of_isOfFinAddOrder
    obtain ⟨r, hr, h⟩ := (AddCommGroup.mem_torsion x.val).mp x.property |>.exists_nsmul_eq_zero
    let g : A →+ C := (AddMonoidHom.snd B C).comp e.toAddMonoidHom
    change IsOfFinAddOrder (g x.val)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨r, hr, (map_nsmul g r x.val).symm.trans ((congrArg g h).trans g.map_zero)⟩
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply e.injective
    exact Prod.ext hxy ((hC x).trans (hC y).symm)
  · intro u
    let m := (n + 2).factorial
    have hm (x : H n 2) : m • x = 0 := ConcreteCategory.congr_hom
      (factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero n (by omega)) x
    have hu : m • u = 0 := nsmul_ext_eq_zero n m hm u
    let y := e.symm (u, 0)
    have hy : IsOfFinAddOrder y := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, Nat.factorial_pos _, by
      apply e.injective
      rw [map_nsmul, map_zero, show e y = (u, 0) from e.apply_symm_apply _]
      exact Prod.ext hu (nsmul_zero m)⟩
    exact ⟨⟨y, hy⟩, congrArg Prod.fst (e.apply_symm_apply (u, 0))⟩

/-- Every annihilator of second integral homology annihilates the torsion in
codimension-three homology of the same rotation quotient. -/
theorem nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_secondHomology
    (n : ℕ) (hn : 3 ≤ n) (m : ℕ)
    (hm : m • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0)
    (x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology ((n + 1).choose 2 - 3))
    (hx : IsOfFinAddOrder x) : m • x = 0 := by
  let e := rotationQuotientCodimensionThreeTorsionEquivExt n hn
  let y : AddCommGroup.torsion (H n ((n + 1).choose 2 - 3)) := ⟨x, hx⟩
  have h : m • e y = 0 := nsmul_ext_eq_zero n m (fun a => ConcreteCategory.congr_hom hm a) _
  exact congrArg Subtype.val (e.injective ((map_nsmul e m y).trans (h.trans e.map_zero.symm)))

/-- Multiplication by eight kills the torsion in the eighteenth integral homology
of the six-sphere rotation quotient. -/
theorem nsmul8_eq_zero_of_isOfFinAddOrder_rotationQuotientSixHomology_eighteen
    (x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 6))).homology 18)
    (hx : IsOfFinAddOrder x) : (8 : ℕ) • x = 0 :=
  nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_secondHomology 6 (by decide) 8
    nsmul8_id_rotationQuotientSixSecondHomology_eq_zero x hx

/-- Transfer from a generalized quaternion subgroup of order sixteen and from cyclic
subgroups of orders three, five, and seven bounds second integral homology in dimension seven. -/
theorem nsmul216_id_rotationQuotientSevenSecondHomology_eq_zero :
    (216 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 7))).homology 2) = 0 :=
  gcd_nsmul_id_eq_zero
    (gcd_nsmul_id_eq_zero
      (gcd_nsmul_id_eq_zero
        (div_sixteen_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 7 (by decide))
        (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 7 3
          (by decide) (by decide) (by decide)))
      (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 7 5
        (by decide) (by decide) (by decide)))
    (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 7 7
      (by decide) (by decide) (by decide))

/-- Multiplication by 216 kills the torsion in degree twenty-five of the seven-sphere
rotation quotient. -/
theorem nsmul216_eq_zero_of_isOfFinAddOrder_rotationQuotientSevenHomology_twentyFive
    (x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 7))).homology 25)
    (hx : IsOfFinAddOrder x) : (216 : ℕ) • x = 0 :=
  nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_secondHomology 7 (by decide) 216
    nsmul216_id_rotationQuotientSevenSecondHomology_eq_zero x hx

end MetricReconstruction
