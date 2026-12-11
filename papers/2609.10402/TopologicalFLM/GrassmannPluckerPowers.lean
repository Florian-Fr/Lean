module

public import TopComb.Cohomology.Grassmann.PluckerPullback
public import TopComb.Cohomology.Grassmann.RootSum
public import TopComb.Cohomology.Integral.CastCoefficients
public import TopComb.Cohomology.Grassmann.PluckerPowers
public import TopologicalFLM.Detection
public import TopologicalFLM.Grassmannians

/-! The maximal Plücker power on every ordinary complex Grassmannian and
the resulting full-dimensional vertex estimates. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry
open CategoryTheory ContinuousMap TauCeti Postnikov IntegralCup LineConfigurations
attribute [local instance 1500] ModuleCat.instLinear

/-- The degree used in the vertex estimate is the real dimension `2r(n-r)`
for every rank and corank. -/
theorem complex_grassmannian_vertices_verified {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (r n : ℕ) (hrn : r ≤ n) (e : HomotopyEquiv K.Realization (CGr r n)) :
    Estimates 2 (2*(r*(n-r))) (Fintype.card V) :=
  complex_grassmannian K complex_grassmannian_input_verified r n hrn e

end TopologicalFLM.Geometry
