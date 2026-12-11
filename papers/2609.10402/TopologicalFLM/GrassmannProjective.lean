module

public import TopComb.Cohomology.Grassmann.Duality
public import TopologicalFLM.HomotopyProjective
public import TopComb.Cohomology.Projective.Real
public import TauCeti.Topology.Grassmannian.Projectivization
public import TopComb.Cohomology.Grassmann.Projective

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Postnikov ContinuousMap
open scoped LinearAlgebra.Projectivization

/-- The explicit projective-space vertex bound for real lines and hyperplanes. -/
theorem real_grassmannian_projective_vertices {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    (k m : ℕ) (hk : k ≤ m+1) (hl : k = 1 ∨ m+1-k = 1)
    (e : HomotopyEquiv K.Realization (finiteGrassmannian ℝ k (m+1))) :
    Real.exp (Real.sqrt (m : ℝ) / 2) / 2 ≤ (Nat.card V : ℝ) := by
  let f := (grassmannProjectivization ℝ hk hl).trans (RealProjectiveSpace.homeomorphProjectivization m).symm
  exact projective_homotopy_triangulation m K (e.trans f.toHomotopyEquiv)

end TopologicalFLM.Geometry
