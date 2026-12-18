module

public import MetricReconstruction.KarcherHadamard
public import TopComb.MetricThickening.RealizationComplex

import MetricReconstruction.OpenRipsWeakEquivalence
import TopComb.Rips.Hausmann
import TauCeti.Topology.CWComplex.Classical.FiniteCWType

@[expose] public section

/-!
# Open realizations of complete CAT(0) spaces

The Karcher retractions make the two metric thickenings contractible.
Their canonical maps from the weak realizations are then homotopy
equivalences by Whitehead's theorem.
-/

noncomputable section

open AbstractSimplicialComplex TopComb TauCeti
open scoped ContinuousMap

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X] [CompleteSpace X] [Nonempty X]

omit [CompleteSpace X] in
private theorem exists_homotopyEquiv_toThickening_of_catZero {K : AbstractSimplicialComplex X}
    (e : ComplexThickening K ≃ₕ X)
    (h : (ComplexThickening.toThickening K).IsWeakHomotopyEquivalence) :
    ∃ E : K.Realization ≃ₕ ComplexThickening K, E.toFun = ComplexThickening.toThickening K := by
  let := TopComb.contractibleSpace_of_catZero (Classical.arbitrary X)
  let := e.contractibleSpace
  let := TopComb.cwType_realization K
  exact ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩

/-- The canonical open Vietoris–Rips barycentric map is a homotopy equivalence
at every positive scale on a nonempty complete CAT(0) space. -/
theorem toThickening_openRips_homotopyEquiv_of_complete_catZero {r : ℝ} (hr : 0 < r) :
    ∃ E : (vietorisRipsLtComplex X hr).Realization ≃ₕ ComplexThickening (vietorisRipsLtComplex X hr),
      E.toFun = ComplexThickening.toThickening (vietorisRipsLtComplex X hr) :=
  exists_homotopyEquiv_toThickening_of_catZero (vietorisRipsLt_karcher_of_complete_catZero hr)
    (toThickening_openRips_isWeakHomotopyEquivalence hr)

/-- The canonical open Čech barycentric map is a homotopy equivalence
at every positive scale on a nonempty complete CAT(0) space. -/
theorem toThickening_openCech_homotopyEquiv_of_complete_catZero {r : ℝ} (hr : 0 < r) :
    ∃ E : (cechLtComplex X hr).Realization ≃ₕ ComplexThickening (cechLtComplex X hr),
      E.toFun = ComplexThickening.toThickening (cechLtComplex X hr) :=
  exists_homotopyEquiv_toThickening_of_catZero (cechLt_karcher_of_complete_catZero hr)
    (toThickening_openCech_isWeakHomotopyEquivalence hr)

end MetricReconstruction
