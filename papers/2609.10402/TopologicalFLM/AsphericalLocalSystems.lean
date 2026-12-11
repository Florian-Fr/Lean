module

public import TopologicalFLM.AsphericalDimension
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TopComb.Cohomology.Dimension.LocalSystems
public import TopComb.Homotopy.PostnikovSection
public import TopologicalFLM.UniversalFactor

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti LocalCoefficientSystem ConnectedCover ContinuousMap

/-- All integral local systems on an aspherical homotopy triangulation satisfy the
same cohomological dimension bound as its fundamental group. -/
theorem local_dimension {V X : Type} [Fintype V] [TopologicalSpace X] [PathConnectedSpace X]
    (K : AbstractSimplicialComplex V) (e : HomotopyEquiv K.Realization X) (ht : Truncated.IsType X 1) :
    LocalLE X (Postnikov.dimension 1 (Fintype.card V)) := by
  have := Postnikov.cw K
  have := e.symm.cwType
  let x := Classical.arbitrary X
  exact (local_dimension_iff_group X ht x _).2 (cohomological_dimension K e ht x)

end TopologicalFLM.Geometry
