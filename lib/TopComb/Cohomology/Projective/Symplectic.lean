module

public import TopComb.Cohomology.Powers
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

@[expose] public section

/-!
# Projective spaces and symplectic classes

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Symplectic.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open scoped Manifold ContDiff
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin (2*m))

end TopComb.Geometry
