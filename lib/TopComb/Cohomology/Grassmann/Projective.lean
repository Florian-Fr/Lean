module

public import TopComb.Cohomology.Grassmann.Duality
public import TopComb.Cohomology.Projective.Real
public import TauCeti.Topology.Grassmannian.Projectivization

@[expose] public section

/-!
# Projective subspaces of Grassmannians

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannProjective.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti Postnikov ContinuousMap
open scoped LinearAlgebra.Projectivization

/-- Lines and hyperplanes over the reals or complexes, identified with projective space. -/
def grassmannProjectivization (𝕜 : Type*) [RCLike 𝕜] {k n : ℕ} (hk : k ≤ n)
    (hl : k = 1 ∨ n-k = 1) : finiteGrassmannian 𝕜 k n ≃ₜ ℙ 𝕜 (Fin n → 𝕜) := by
  let e := (finiteGrassmannian.projectivizationHomeomorph 𝕜 n).symm
  by_cases h : k = 1
  · subst k; exact e
  · exact (grassmannDuality 𝕜 (l := 1) (by omega)).trans e

end TopComb.Geometry
