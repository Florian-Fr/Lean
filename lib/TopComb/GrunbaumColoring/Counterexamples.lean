module

public import TopComb.GrunbaumColoring.EveryGenus
public import TopComb.GrunbaumColoring.GrunbaumColorings

/-!
# Triangulated surfaces without Grünbaum colouring

* `TopComb.GrunbaumColoring.HasPolyhedralEmbedding.exists_triangulation`: the dual of a cubic graph
  with a polyhedral embedding and without Tait colouring is a triangulated surface without Grünbaum
  colouring.
* `TopComb.GrunbaumColoring.exists_triangulation_genus_three`,
  `TopComb.GrunbaumColoring.exists_triangulation_genus_four`: triangulations of the closed
  orientable surfaces of genus three and four without Grünbaum colouring (the dual form of Theorem 1
  of arXiv:2612.12823).
* `TopComb.GrunbaumColoring.exists_triangulation_of_three_le`: **for every `g ≥ 3` the closed
  orientable surface of genus `g` has a triangulation without Grünbaum colouring.**

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GrunbaumColoring

/-- The dual triangulation of a cubic graph with a polyhedral embedding in the orientable surface of
genus `g` and without Tait colouring: a triangulation of this surface without Grünbaum colouring,
with one triangle for each vertex of the graph. -/
theorem HasPolyhedralEmbedding.exists_triangulation {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsCubic G) {g : ℕ} (h : HasPolyhedralEmbedding G g) (hG' : ¬ G.EdgeColorable 3) :
    ∃ (ι : Type) (_ : DecidableEq ι) (K : PreAbstractSimplicialComplex ι),
      IsTriangulatedSurface K ∧ IsConnectedComplex K ∧ IsOrientable K ∧
      Nonempty (Nerve.Poly K ≃ₜ WordSpace (SurfaceType.orientable g).word) ∧
      2 * (K.faceCount 0 : ℤ) = 4 - 4 * g + Nat.card V ∧ K.faceCount 2 = Nat.card V ∧
      ¬ ∃ c, IsGrunbaumColoring K c := by
  obtain ⟨R, hR, hR'⟩ := h
  refine ⟨R.Face, inferInstance, R.dualComplex,
    RotationSystem.isTriangulatedSurface_dualComplex hG hR'.1 hR'.shareAtMostOneEdge,
    RotationSystem.isConnectedComplex_dualComplex hG hR.1,
    RotationSystem.isOrientable_dualComplex hG hR'.1 hR'.shareAtMostOneEdge,
    RotationSystem.nonempty_dualComplex_homeomorph hG hR' hR, ?_,
    RotationSystem.faceCount_two_dualComplex hG hR', fun h1 =>
      hG' ((RotationSystem.exists_isGrunbaumColoring_dualComplex_iff hG hR').1 h1)⟩
  rw [RotationSystem.faceCount_zero_dualComplex]
  have h1 := two_mul_card_edgeSet G
  rw [hG.card_dart] at h1
  have h2 := hR.2
  rw [RotationSystem.eulerChar] at h2
  omega

/-- **The closed orientable surface of genus three has a triangulation without Grünbaum colouring**,
with 23 vertices and 54 triangles (the dual form of Theorem 1 of arXiv:2612.12823). -/
theorem exists_triangulation_genus_three :
    ∃ (ι : Type) (_ : DecidableEq ι) (K : PreAbstractSimplicialComplex ι),
      IsTriangulatedSurface K ∧ IsConnectedComplex K ∧ IsOrientable K ∧
      Nonempty (Nerve.Poly K ≃ₜ WordSpace (SurfaceType.orientable 3).word) ∧
      K.faceCount 0 = 23 ∧ K.faceCount 2 = 54 ∧ ¬ ∃ c, IsGrunbaumColoring K c := by
  obtain ⟨ι, _, K, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hasPolyhedralEmbedding_genusThreeGraph.exists_triangulation isCubic_genusThreeGraph
      not_edgeColorable_genusThreeGraph
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h5 h6
  exact ⟨ι, _, K, h1, h2, h3, h4, by omega, h6, h7⟩

/-- **The closed orientable surface of genus four has a triangulation without Grünbaum colouring**,
with 27 vertices and 66 triangles (the dual form of Theorem 1 of arXiv:2612.12823). -/
theorem exists_triangulation_genus_four :
    ∃ (ι : Type) (_ : DecidableEq ι) (K : PreAbstractSimplicialComplex ι),
      IsTriangulatedSurface K ∧ IsConnectedComplex K ∧ IsOrientable K ∧
      Nonempty (Nerve.Poly K ≃ₜ WordSpace (SurfaceType.orientable 4).word) ∧
      K.faceCount 0 = 27 ∧ K.faceCount 2 = 66 ∧ ¬ ∃ c, IsGrunbaumColoring K c := by
  obtain ⟨ι, _, K, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hasPolyhedralEmbedding_genusFourGraph.exists_triangulation isCubic_genusFourGraph
      not_edgeColorable_genusFourGraph
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h5 h6
  exact ⟨ι, _, K, h1, h2, h3, h4, by omega, h6, h7⟩

/-- **Grünbaum's conjecture has counterexamples in every orientable genus at least three** (title of
arXiv:2612.12823). For every `g ≥ 3` there is a triangulated surface with `23 + 4 (g - 3)` vertices
and `54 + 12 (g - 3)` triangles that is homeomorphic to the closed orientable surface of genus `g`
and has no Grünbaum colouring. -/
theorem exists_triangulation_of_three_le (g : ℕ) (hg : 3 ≤ g) :
    ∃ (ι : Type) (_ : DecidableEq ι) (K : PreAbstractSimplicialComplex ι),
      IsTriangulatedSurface K ∧ IsConnectedComplex K ∧ IsOrientable K ∧
      Nonempty (Nerve.Poly K ≃ₜ WordSpace (SurfaceType.orientable g).word) ∧
      K.faceCount 0 = 23 + 4 * (g - 3) ∧ K.faceCount 2 = 54 + 12 * (g - 3) ∧
      ¬ ∃ c, IsGrunbaumColoring K c := by
  obtain ⟨G, hG, h, hG'⟩ := exists_not_edgeColorable_of_three_le g hg
  obtain ⟨ι, _, K, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_triangulation hG hG'
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h5 h6
  exact ⟨ι, _, K, h1, h2, h3, h4, by omega, h6, h7⟩

end TopComb.GrunbaumColoring
