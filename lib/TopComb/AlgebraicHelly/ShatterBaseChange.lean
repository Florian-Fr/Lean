module

public import TopComb.AlgebraicHelly.ShatterDepth
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.FieldTheory.RatFunc.Defs

/-! # Field extension preserves the singular Betti input

An infinite extension of the field of two elements supplies the distinct
Vandermonde parameters while preserving the singular homology dimensions. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology TensorProduct

namespace TopComb.AlgebraicHelly

variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable (X : TopCat) (q : ℕ)

/-- Singular homology of `X` in degree `q` with coefficients in the field `F`. -/
abbrev fieldHomology (F : Type) [Field F] :=
  (((singularHomologyFunctor (ModuleCat.{0} F) q).obj (ModuleCat.of F F)).obj X)

/-- Singular homology commutes with extension between fields,
by the exact coproduct-preserving extension-of-scalars functor. -/
def shatterHomologyBaseChange :
    K ⊗[k] fieldHomology X q k ≃ₗ[K] fieldHomology X q K := by
  let E := ModuleCat.extendScalars.{0,0,0} (algebraMap k K)
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k K))
  have : E.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels E
  let h := E.singularHomologyFunctorObjCompIso (ModuleCat.of k k) q
  let e := (ModuleCat.extendScalarsAlgebraMapIso (S := K) (ModuleCat.of k k)).trans
    (TensorProduct.AlgebraTensorModule.rid k K K).toModuleIso
  let φ := (singularHomologyFunctor (ModuleCat.{0} K) q).mapIso e
  exact (ModuleCat.extendScalarsAlgebraMapIso (S := K) (fieldHomology X q k)).symm.toLinearEquiv.trans
    ((h.app X).toLinearEquiv.trans (φ.app X).toLinearEquiv)

/-- Betti dimensions are unchanged by extending the coefficient field. -/
theorem shatter_finrank_baseChange :
    Module.finrank K (fieldHomology X q K) = Module.finrank k (fieldHomology X q k) := by
  rw [← (shatterHomologyBaseChange k K X q).finrank_eq,Module.finrank_baseChange]

/-- Finiteness of a singular Betti number passes to the extension field. -/
theorem shatter_finite_baseChange [Module.Finite k (fieldHomology X q k)] :
    Module.Finite K (fieldHomology X q K) :=
  (shatterHomologyBaseChange k K X q).finiteDimensional

end TopComb.AlgebraicHelly
