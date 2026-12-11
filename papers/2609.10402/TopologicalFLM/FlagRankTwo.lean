module

public import TopologicalFLM.FaceProductsAndLines
public import TopComb.Cohomology.Flags.RankTwo

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry
open TauCeti Postnikov ContinuousMap

/-- The first positive-dimensional full flag manifold has the projective-line vertex bound. -/
theorem flags_two_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (e : HomotopyEquiv K.Realization (Flags 2)) : Estimates 2 2 (Fintype.card V) :=
  complex_grassmannian_lines K 1 (e.trans flagsTwoHomeomorph.toHomotopyEquiv)

end TopologicalFLM.Geometry
