module

public import TopologicalFLM.CellCochainCoordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory MonoidalCategory TauCeti FieldMatrix
attribute [local instance 1500] ModuleCat.instLinear
variable {V F : Type} [LinearOrder V] [Field F] {K : AbstractSimplicialComplex V} {fs : Facets V}
variable (P : OrderedPresentation fs K)

/-- The cellular homology comparison and the field-valued Kronecker pairing identify the two
additive cohomology groups. This equivalence does not specify the behavior of cup products. -/
def cellularAdditiveEquiv (d : ℕ) : Hspace F fs d ≃ₗ[F] HF F K.Realization d :=
  let _ : CategoryTheory.Injective (RF F) := (Module.injective_iff_injective_object F F).mp
    (Module.injective_of_isSemisimpleRing F F)
  let homology := orderedSimplicialHomologyIsoSingularHomology K F d
  (orderedCohomologyEquiv P d).trans
    ((TauCeti.ChainComplex.kroneckerEquiv F (orderedSimplicialChainComplex K F) (RF F) d).trans
      ((Linear.homCongr F homology (Iso.refl (RF F))).trans
        ((TopCat.of K.Realization).singularKroneckerEquiv F d).symm))

include P

/-- The computed basis size is the singular Betti number in the same degree. -/
theorem ordered_betti [DecidableEq F] (d : ℕ) : rank F fs d = Module.finrank F (HF F K.Realization d) := by
  have e := (coordinatesEquiv (F := F) fs d).trans (cellularAdditiveEquiv P d)
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using e.finrank_eq

/-- For the particular affine restriction, injectivity and surjectivity are equivalent. -/
theorem affine_injective_iff_surjective (d : ℕ) :
    Function.Injective (singularToFaces (F := F) fs P.presentation P.carried d) ↔
      Function.Surjective (singularToFaces (F := F) fs P.presentation P.carried d) := by
  let e := cellularAdditiveEquiv (F := F) P d
  let := Module.Finite.equiv e
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm.finrank_eq

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
