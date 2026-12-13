module

public import TopComb.Kneser.SphereKneser
public import TopComb.Polytope.BoundaryCx

/-!
# Kneser graphs of the missing faces of spheres

Theorem 5.3 of arXiv:1607.01003 and the two facts about polytopes it is applied to in Section 5:
the boundary complex of a simplicial polytope triangulates a sphere, and neighborly
`2d`-polytopes are simplicial.

A triangulation of `S^{d-1}` on `N + 1` vertices is a complex `K : Cx N` whose realization is
homeomorphic to the unit sphere of `ℝ^d`. A polytope is given by its points
`p : Fin (N + 1) → ℝ^d` (`TopComb.Polytope.hull`); its boundary complex
`TopComb.Polytope.boundaryCx p` has as faces the nonempty vertex sets in a supporting hyperplane.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Polytope

namespace IntersectionPatterns

variable {N : ℕ}

/-- **Theorem 5.3 of arXiv:1607.01003.** If `K` is a triangulation of `S^{d-1}` on the `N + 1`
vertices of `Δ_N`, then `χ(KG²(K, Δ_N)) = N + 1 - d`. -/
theorem theorem_5_3 (K : Cx N) {d : ℕ}
    (hK : Nonempty (K.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    familyChromatic 2 (K.minNonfaces (Cx.full N)) = N + 1 - d :=
  familyChromatic_minNonfaces_of_homeomorph_sphere K hK.some

/-- The proof of Theorem 5.3: the cone over `K` has the same missing faces as `K`. -/
theorem theorem_5_3_cone_minNonfaces (K : Cx N) :
    (Cx.cone K).minNonfaces (Cx.full (N + 1)) =
      (fun σ => σ.map Fin.castSuccEmb) '' K.minNonfaces (Cx.full N) :=
  Cx.minNonfaces_cone K

/-- The proof of Theorem 5.3: the cone over a triangulation of `S^{d-1}` embeds into `ℝ^d`. -/
theorem theorem_5_3_cone_embedding (K : Cx N) {d : ℕ}
    (hK : Nonempty (K.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∃ f : (Fin (N + 1 + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f (Cx.cone K).space ∧ Set.InjOn f (Cx.cone K).space :=
  exists_coneEmbedding K hK.some

/-- Section 5 of arXiv:1607.01003: the boundary complex of a simplicial `d`-polytope is a
triangulation of `S^{d-1}`. -/
theorem boundary_sphere {d : ℕ} {p : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    (hsimp : IsSimplicialConfig p) (hint : (interior (hull p)).Nonempty) :
    Nonempty ((boundaryCx p).space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  nonempty_homeomorph_sphere hsimp hint

/-- Theorem 5.3 for the boundary of a simplicial `d`-polytope on `N + 1` vertices:
`χ(KG²(∂P, Δ_N)) = N + 1 - d`. -/
theorem theorem_5_3_polytope {d : ℕ} {p : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    (hsimp : IsSimplicialConfig p) (hint : (interior (hull p)).Nonempty) :
    familyChromatic 2 ((boundaryCx p).minNonfaces (Cx.full N)) = N + 1 - d :=
  theorem_5_3 _ (boundary_sphere hsimp hint)

/-- Section 5 of arXiv:1607.01003: neighborly `2d`-polytopes are simplicial. -/
theorem neighborly_simplicial {d : ℕ} {p : Fin (N + 1) → EuclideanSpace ℝ (Fin (2 * d))}
    (hn : IsNeighborly p d) : IsSimplicialConfig p :=
  isSimplicialConfig_of_isNeighborly (by simp) hn

end IntersectionPatterns
