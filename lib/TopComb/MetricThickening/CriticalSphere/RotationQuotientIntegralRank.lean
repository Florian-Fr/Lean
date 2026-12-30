module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalSeven
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients

public section

/-!
# Integral ranks in codimension three

Rationalization of integral singular homology preserves rank.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra TauCeti TopComb
open scoped nonZeroDivisors

namespace TopComb.CriticalSphere

open RegularFrame

/-- The rank of integral singular homology is its rational Betti number. -/
theorem finrank_singularHomology_int_eq_rat (X : TopCat.{0}) (j : ℕ) :
    Module.finrank ℤ (((singularChains ℤ).obj X).homology j) =
      Module.finrank ℚ (((singularChains ℚ).obj X).homology j) := by
  let H := ((singularChains ℤ).obj X).homology j
  let e := (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X)
  let eQ := (ModuleCat.extendScalars (Int.castRingHom ℚ)).mapIso e.symm ≪≫
    (TopCat.toSSet.obj X).homologyExtendScalarsIso (Int.castRingHom ℚ) j
  calc
    Module.finrank ℤ H = Module.finrank ℤ (TensorProduct ℤ ℚ H) :=
      (IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ H 1) le_rfl).symm
    _ = Module.finrank ℚ (TensorProduct ℤ ℚ H) := (IsFractionRing.finrank_right_eq ℤ ℚ (TensorProduct ℤ ℚ H)).symm
    _ = _ := eQ.toLinearEquiv.finrank_eq

/-- The integral homology of each rotation quotient for the four- through seven-spheres
has rank one in codimension three. -/
theorem finrank_rotationQuotientCodimensionThreeIntegralHomology (n : ℕ)
    (hn : 4 ≤ n) (hn' : n ≤ 7) :
    Module.finrank ℤ (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 3)) = 1 := by
  rw [finrank_singularHomology_int_eq_rat]
  interval_cases n
  · exact finrank_rotationQuotientFourRationalHomology_seven
  · rw [finrank_rotationQuotientFiveRationalHomology]
    decide
  · rw [finrank_rotationQuotientSixRationalHomology]
    decide
  · change Module.finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 7)) 25) = 1
    rw [finrank_rotationQuotientSevenRationalHomology]
    decide

end TopComb.CriticalSphere
