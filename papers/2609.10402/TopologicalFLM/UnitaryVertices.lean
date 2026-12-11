module

public import TopComb.Cohomology.LieGroups.BottClass
public import TopologicalFLM.UnitaryBottDetection
public import TopComb.Cohomology.Steenrod.CircleProduct
import all TopComb.Cohomology.Steenrod.CupOneIterates
import all TopologicalFLM.CupOneSquares
import all TopologicalFLM.UnitaryRankDetection
import all TopComb.Cohomology.LieGroups.LineRotationBlocks
import all TopComb.Cohomology.Steenrod.CupOneSquares
import all TopologicalFLM.UnitaryBottDetection
import all TopComb.Cohomology.Steenrod.CircleProduct
public import TopComb.Cohomology.LieGroups.UnitaryCupOne
public import TopologicalFLM.Detection

/-! The mod-two Bott calculation on CP¹ and the unitary vertex estimates.
The generator of H³(U(2)) pulls back to the circle generator times the
hyperplane class. Its dyadic cup-one iterates detect all unitary and special
unitary ranks, using only singular cochains and finite-dimensional geometry. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry
open CategoryTheory HomologicalComplex TauCeti ContinuousMap Postnikov CupOne LineRotation
open scoped unitInterval
attribute [local instance 1500] ModuleCat.instLinear

/-- The rank-dependent vertex estimates for all finite simplicial homotopy
models of SU(n) and U(n), with the stronger dyadic degree also retained. -/
theorem unitary_vertices_verified {n : ℕ} (hn : 2≤n) {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) :
    let bounds := Estimates 3 (degree (seq (Nat.log 2 (n-1)))) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V)
    (HomotopyEquiv K.Realization (SU n) → bounds) ∧ (HomotopyEquiv K.Realization (Unitary n) → bounds) :=
  both_vertex_bounds_of_bottom unitary_bott_bottom hn K

end TopologicalFLM.Geometry
