module

public import TopComb.Rigidity.Pseudomanifold
public import TopComb.ShellableCount.Basic

/-!
# The topological sphere condition in the shellable count

Among shellable complexes in positive dimension, triangulating the
topological sphere is equivalent to being a combinatorial sphere.
-/

@[expose] public section

open TopComb.FaceNumbers TopComb.ShellableCount

namespace TopComb.SphereCounts

/-- A shellable triangulation of a topological sphere is a combinatorial sphere. -/
theorem spheres_iff {D N : ℕ} {K : PreAbstractSimplicialComplex ℕ} (hd : 1 ≤ D) :
    K ∈ spheres D N ↔ K.IsShellable D ∧
      Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) ∧
      ∀ v : ℕ, {v} ∈ K ↔ v < N := by
  constructor
  · exact fun ⟨hs,hc,hv⟩ => ⟨hs, nonempty_homeomorph_sphere_of_isCombinatorialSphere hc, hv⟩
  · rintro ⟨hs,⟨e⟩,hv⟩
    have hm := Rigidity.isNormalPseudomanifold_of_homeomorph_sphere hd hs.finite_faces e
    exact ⟨hs, hs.isCombinatorialSphere_of_isClosedWeakPseudomanifold hd
      (ne_bot_of_homeomorph_sphere e) hm.1, hv⟩

end TopComb.SphereCounts
