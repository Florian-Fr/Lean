module

public import TopologicalFLM.GrassmannDuality
public import TopologicalFLM.HomotopyProjective
public import TopologicalFLM.RealProjectivePowers
public import TauCeti.Topology.Grassmannian.Projectivization

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open TauCeti Postnikov ContinuousMap
open scoped LinearAlgebra.Projectivization

/-- Lines and hyperplanes over the reals or complexes, identified with projective space. -/
def grassmannProjectivization (𝕜 : Type*) [RCLike 𝕜] {k n : ℕ} (hk : k ≤ n)
    (hl : k = 1 ∨ n-k = 1) : finiteGrassmannian 𝕜 k n ≃ₜ ℙ 𝕜 (Fin n → 𝕜) := by
  let e := (finiteGrassmannian.projectivizationHomeomorph 𝕜 n).symm
  by_cases h : k = 1
  · subst k; exact e
  · exact (grassmannDuality 𝕜 (l := 1) (by omega)).trans e

/-- The explicit projective-space vertex bound for real lines and hyperplanes. -/
theorem real_grassmannian_projective_vertices {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    (k m : ℕ) (hk : k ≤ m+1) (hl : k = 1 ∨ m+1-k = 1)
    (e : HomotopyEquiv K.Realization (finiteGrassmannian ℝ k (m+1))) :
    Real.exp (Real.sqrt (m : ℝ) / 2) / 2 ≤ (Nat.card V : ℝ) := by
  let f := (grassmannProjectivization ℝ hk hl).trans (RealProjectiveSpace.homeomorphProjectivization m).symm
  exact projective_homotopy_triangulation m K (e.trans f.toHomotopyEquiv)

end TopologicalFLM.Geometry
