module

public import TopComb.ShatterHelly.TopThin
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Extension of the coefficient field

The Betti numbers of a space over a field and over an extension of the field agree, and a space that
is thin over a field is thin over every extension. Hence a field with sufficiently many elements can
be used in the proof of an inequality for Betti numbers.

## Main results

* `TopComb.ShatterHelly.fieldHomologyBaseChange`: the homology over the extension is the extension
  of scalars of the homology.
* `TopComb.ShatterHelly.betti_baseChange`, `TopComb.ShatterHelly.finite_baseChange`,
  `TopComb.ShatterHelly.IsThin.baseChange`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace TensorProduct

universe u

namespace TopComb.ShatterHelly

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable (X : Type u) [TopologicalSpace X] (q : ℕ)

/-- Singular homology commutes with extensions of the coefficient field. -/
def fieldHomologyBaseChange : K ⊗[k] fieldHomology k X q ≃ₗ[K] fieldHomology K X q := by
  let E := ModuleCat.extendScalars.{u,u,u} (algebraMap k K)
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k K))
  have : E.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels E
  let h := E.singularHomologyFunctorObjCompIso (ModuleCat.of k k) q
  let e := (ModuleCat.extendScalarsAlgebraMapIso (S := K) (ModuleCat.of k k)).trans
    (TensorProduct.AlgebraTensorModule.rid k K K).toModuleIso
  let φ := (singularHomologyFunctor (ModuleCat.{u} K) q).mapIso e
  exact (ModuleCat.extendScalarsAlgebraMapIso (S := K)
    (fieldHomology k X q)).symm.toLinearEquiv.trans
      ((h.app (TopCat.of X)).toLinearEquiv.trans (φ.app (TopCat.of X)).toLinearEquiv)

/-- The Betti numbers do not change if the coefficient field is extended. -/
theorem betti_baseChange : betti K X q = betti k X q := by
  rw [betti, ← (fieldHomologyBaseChange k K X q).finrank_eq, Module.finrank_baseChange]

/-- The finiteness of a Betti number passes to field extensions. -/
theorem finite_baseChange [Module.Finite k (fieldHomology k X q)] :
    Module.Finite K (fieldHomology K X q) :=
  (fieldHomologyBaseChange k K X q).finiteDimensional

variable {X} in
/-- Thinness passes to field extensions. -/
theorem IsThin.baseChange {d : ℕ} (h : IsThin k d X) : IsThin K d X := by
  intro U q hq
  have h0 := h U q hq
  have : Subsingleton (fieldHomology k U q) := ModuleCat.subsingleton_of_isZero h0
  have : Subsingleton (K ⊗[k] fieldHomology k U q) := inferInstance
  exact @ModuleCat.isZero_of_subsingleton _ _ _
    (fieldHomologyBaseChange k K U q).symm.toEquiv.subsingleton

/-- Every field is contained in an infinite field in the same universe. -/
theorem infinite_ratFunc : Infinite (RatFunc k) :=
  (RatFunc.transcendental_X (K := k)).infinite

end TopComb.ShatterHelly
