module

public import MetricReconstruction.RotationQuotientPoincareDuality
public import MetricReconstruction.RotationQuotientRationalFour

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.TensorProduct.Finite
import MetricReconstruction.RotationQuotientSpinFinite
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

public section

/-! # Complementary-degree rational homology of simplex rotation quotients -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Module TauCeti

namespace MetricReconstruction

open RegularFrame

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

private abbrev rationalRestriction : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom ℚ)

private abbrev rationalModule : ModuleCat.{0} ℤ :=
  rationalRestriction.obj (ModuleCat.of ℚ ℚ)

private abbrev integralUnit : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Integral singular cochains with rational coefficients give the rational dual
of homology, by the Kronecker pairing and extension of scalars. -/
private def integralCohomologyEquivRationalDual (X : TopCat.{0}) (p : ℕ) :
    X.singularCohomology integralUnit ℤ rationalModule p ≃+
      Module.Dual ℚ (fieldHomology ℚ X p) := by
  let f := Int.castRingHom ℚ
  let eH := (TopCat.toSSet.obj X).homologyExtendScalarsIso f p
  let : Injective rationalModule := by
    change Injective (ModuleCat.of ℤ ℚ)
    exact (AddCommGrpCat.injective_as_module_iff ℚ).mpr inferInstance
  let : (ModuleCat.extendScalars f).Additive :=
    Functor.additive_of_preserves_binary_products _
  let eK := X.singularKroneckerEquiv (R := integralUnit) (M := rationalModule) ℤ p
  let eA := (ModuleCat.extendRestrictScalarsAdj f).homAddEquiv
    ((TopCat.toSSet.obj X).homology integralUnit p) (ModuleCat.of ℚ ℚ)
  exact eK.toAddEquiv.trans (eA.symm.trans
    (ModuleCat.homAddEquiv.trans eH.symm.toLinearEquiv.dualMap.toAddEquiv))

/-- Integral singular homology with rational coefficients is the restriction
of the homology computed from rational singular chains. -/
private def rationalHomologyRestrictionIso (X : TopCat.{0}) (q : ℕ) :
    rationalRestriction.obj (fieldHomology ℚ X q) ≅
      (TopCat.toSSet.obj X).homology rationalModule q :=
  (rationalRestriction.singularHomologyFunctorObjCompIso (ModuleCat.of ℚ ℚ) q).app X

/-- Poincaré duality identifies rational homology in degree `q` with the
rational linear dual of homology in the complementary degree `p`. -/
def rotationQuotientRationalHomologyDualEquiv (n : ℕ) (hn : 3 ≤ n) (p q : ℕ)
    (h : p + q = (n + 1).choose 2) :
    fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) q ≃ₗ[ℚ]
      Module.Dual ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) p) := by
  let X := TopCat.of (SimplexRotationQuotient n)
  let eP := rotationQuotientPoincareDualityIso n hn rationalModule p q h
  let e := ((rationalHomologyRestrictionIso X q).toLinearEquiv.toAddEquiv.trans
    eP.symm.toLinearEquiv.toAddEquiv).trans (integralCohomologyEquivRationalDual X p)
  exact LinearEquiv.ofBijective e.toAddMonoidHom.toRatLinearMap e.bijective

/-- Rational Poincaré duality between singular cohomology computed over
`ℚ` and singular homology in the complementary degree. -/
def rotationQuotientRationalPoincareDualityEquiv (n : ℕ) (hn : 3 ≤ n) (p q : ℕ)
    (h : p + q = (n + 1).choose 2) :
    (TopCat.of (SimplexRotationQuotient n)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p ≃ₗ[ℚ]
      fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) q :=
  ((TopCat.of (SimplexRotationQuotient n)).singularCohomologyDualEquiv p).trans
    (rotationQuotientRationalHomologyDualEquiv n hn p q h).symm

/-- The rational Betti numbers of the simplex rotation quotient agree in
complementary degrees. -/
theorem finrank_rotationQuotientRationalHomology_eq_compl (n : ℕ) (hn : 3 ≤ n) (p q : ℕ)
    (h : p + q = (n + 1).choose 2) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) p) =
      finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) q) := by
  exact Subspace.dual_finrank_eq.symm.trans
    (rotationQuotientRationalHomologyDualEquiv n hn p q h).finrank_eq.symm

/-- The rational homology of each simplex rotation quotient of dimension parameter
at least two is finite-dimensional, by extension of scalars and transfer. -/
theorem finite_rotationQuotientRationalHomology (n j : ℕ) (hn : 2 ≤ n) :
    Module.Finite ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) j) := by
  let X := TopCat.of (realCliffordSpinGroupZero (n + 1))
  let S := TopCat.toSSet.obj X
  let f := Int.castRingHom ℚ
  let A : ModuleCat.{0} ℤ := S.homology integralUnit j
  let eI := (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X)
  let : Module.Finite ℤ A :=
    (Module.Finite.equiv_iff eI.toLinearEquiv).mpr (finite_spinIntegralHomology (n + 1) (by omega) j)
  let : Module.Finite ℚ ((ModuleCat.extendScalars f).obj A) := by
    let : Algebra ℤ ℚ := f.toAlgebra
    change Module.Finite ℚ (TensorProduct ℤ ℚ A)
    infer_instance
  let e := S.homologyExtendScalarsIso f j ≪≫ spinRationalHomologyIsoRotation n j hn ≪≫
    rotationQuotientRationalHomologyIso n j
  exact Module.Finite.equiv e.toLinearEquiv

/-- Complementary rational homology groups are linearly equivalent. The
equivalence is obtained from the equality of their finite dimensions. -/
def rotationQuotientRationalHomologyComplementEquiv (n : ℕ) (hn : 3 ≤ n) (p q : ℕ)
    (h : p + q = (n + 1).choose 2) :
    fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) p ≃ₗ[ℚ]
      fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) q := by
  let : Module.Finite ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) p) :=
    finite_rotationQuotientRationalHomology n p (by omega)
  let : Module.Finite ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) q) :=
    finite_rotationQuotientRationalHomology n q (by omega)
  exact LinearEquiv.ofFinrankEq _ _
    (finrank_rotationQuotientRationalHomology_eq_compl n hn p q h)

end MetricReconstruction
