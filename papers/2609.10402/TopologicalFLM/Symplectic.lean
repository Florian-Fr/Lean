module

public import TopologicalFLM.GeometricPowers
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open scoped Manifold ContDiff
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin (2*m))

end TopologicalFLM.Geometry
