module

public import TopComb.TriangulatedSurfaces.Coloring
public import TopComb.TriangulatedSurfaces.Models

/-!
# Triangulated surfaces: overview and examples

This is the entry module of the folder `TopComb.TriangulatedSurfaces`. A finite simplicial complex
`K` is a triangulated closed surface, `TopComb.TriangulatedSurfaces.IsTriangulatedSurface K`, if the
link of every vertex is a cycle. The Euler characteristic is denoted by `χ`, and the numbers of
vertices, edges and triangles by `n`, `f₁`, `f₂`.

## Definitions and realizations

* `TopComb.TriangulatedSurfaces.isTriangulatedSurface_iff`: `K` is a triangulated closed surface if
  and only if every face is in a triangle, every edge is in exactly two triangles, and the links of
  the vertices are connected.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_chartedSpace`,
  `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isManifoldWithBoundaryOfDim`: the polyhedron
  is a closed topological surface.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_nontrivial_redHom`: a
  connected triangulated surface has a coherent orientation of the triangles if and only if its
  second homology with integer coefficients is not zero.

## The classification

A surface is given by a polygon whose sides are identified in pairs, as a cyclic word in letters
`a` and `a⁻¹`.

* `TopComb.TriangulatedSurfaces.IsSurfaceWord.exists_wordEquiv`: every word in which each letter
  occurs twice can be brought into the normal form `a a⁻¹`, `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹`
  or `a₁ a₁ ⋯ a_k a_k` by cutting and pasting.
* `TopComb.TriangulatedSurfaces.SurfaceType.eq_of_homeomorph`: the surfaces of different normal
  forms are not homeomorphic.
* `TopComb.TriangulatedSurfaces.existsUnique_surfaceType`: every connected closed surface is
  homeomorphic to the surface of exactly one normal form.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_iff`: two connected
  triangulated surfaces are homeomorphic if and only if they have the same Euler characteristic and
  both or none of them are orientable.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_sphere_iff`: a connected
  triangulated surface is a sphere if and only if `χ = 2`.

## Numbers of faces and colourings

* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_one_eq`,
  `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_two_eq`: `f₁ = 3 (n - χ)` and
  `f₂ = 2 (n - χ)`.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.heawood_le`: `n ≥ (7 + √(49 - 24 χ)) / 2`.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neighborly_iff`: equality in Heawood's
  inequality `n (n - 7) ≥ -6 χ` holds exactly for the neighbourly triangulations.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_le`: a graph with at least two edges in
  the 1-skeleton has at most `3 m - 3 χ` edges, where `m` is its number of vertices.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.colorable`: Heawood's bound for the chromatic
  number of the graphs in the 1-skeleton, for `χ ≤ 0`.

## Examples

* The boundary of the tetrahedron is a sphere
  (`TopComb.TriangulatedSurfaces.nonempty_tetrahedronBoundary_homeomorph_sphere`).
* The complex with 6 vertices is a projective plane
  (`TopComb.TriangulatedSurfaces.nonempty_projectivePlaneSix_homeomorph`).
* The complex with 7 vertices is a torus
  (`TopComb.TriangulatedSurfaces.nonempty_torusSeven_homeomorph_torus`).

The examples below treat the Klein bottle, the connected sum of a torus and a projective plane, and
colourings of graphs on the torus.

## References

* P. J. Heawood, *Map-colour theorem*, Quart. J. Pure Appl. Math. 24 (1890), 332–338.
* W. S. Massey, *A Basic Course in Algebraic Topology*, Springer, 1991, Chapter I.
* J. R. Munkres, *Topology*, second edition, Prentice Hall, 2000, Chapter 12.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.ManifoldFaceNumbers
  TopComb.Pseudomanifold

namespace TopComb.TriangulatedSurfaces

/-- The words `a b a⁻¹ b` and `a a b b` describe the same surface, the Klein bottle. -/
example : WordEquiv [(0, true), (1, true), (0, false), (1, true)]
    (SurfaceType.nonorientable 1).word := by
  -- after a cyclic rotation the two letters `b` are made consecutive
  have h1 := (WordEquiv.rotate [(0, true)] [(1, true), (0, false), (1, true)]).trans
    (WordEquiv.square (x := (1, true)) (Q := [(0, false)]) (P := [(0, true)]) (by simp) (by simp))
  -- the word `b b a⁻¹ a⁻¹` is renamed
  have h2 := nonempty_homeomorph_rename (single [(1, true), (1, true), (0, false), (0, false)])
    (fun n => 1 - n) (fun n => n == 0) (by decide)
  have h3 : (fun i => (single [(1, true), (1, true), (0, false), (0, false)] i).map
      fun x => (1 - x.1, x.2 ^^ (x.1 == 0))) = single (SurfaceType.nonorientable 1).word :=
    funext (by decide)
  rw [h3] at h2
  exact h1.trans h2

/-- A torus with a crosscap is a sphere with three crosscaps. -/
example : ∃ t : SurfaceType, WordEquiv
    [(2, true), (2, true), (0, true), (1, true), (0, false), (1, false)] t.word ∧
      ¬ t.IsOrientable := by
  obtain ⟨t, h, h'⟩ := IsSurfaceWord.exists_wordEquiv
    (u := [(2, true), (2, true), (0, true), (1, true), (0, false), (1, false)])
    (isSurfaceWord_iff_count.2 fun a => by
      simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega) (by simp)
  exact ⟨t, h, fun ht => absurd (h'.1 ht) (by decide)⟩

/-- Graphs in the 1-skeleton of a triangulated torus are colourable with seven colours. -/
example {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (h : IsTriangulatedSurface K) (hc : IsConnectedComplex K) (hchi : K.eulerChar = 0)
    (G : SimpleGraph ι) (hG : ∀ x y, G.Adj x y → ({x, y} : Finset ι) ∈ K) : G.Colorable 7 := by
  refine (h.colorable hc hchi.le G hG).mono (Nat.floor_le_of_le ?_)
  rw [hchi, show (49 : ℝ) - 24 * ((0 : ℤ) : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Six colours do not suffice: the complete graph with seven vertices is the 1-skeleton of a
triangulated torus. -/
example : (∀ x y, (⊤ : SimpleGraph (Fin 7)).Adj x y → ({x, y} : Finset (Fin 7)) ∈ torusSeven) ∧
    ¬ (⊤ : SimpleGraph (Fin 7)).Colorable 6 := by
  have hv : ∀ x : Fin 7, ({x} : Finset (Fin 7)) ∈ torusSeven := fun x => by
    rw [mem_torusSeven]
    revert x
    decide
  refine ⟨fun x y _ => isNeighborly_torusSeven x y (hv x) (hv y), fun h => ?_⟩
  have h1 := SimpleGraph.IsClique.card_le_of_colorable
    (G := (⊤ : SimpleGraph (Fin 7))) (s := Finset.univ) (fun x _ y _ hxy => hxy) h
  simp at h1

end TopComb.TriangulatedSurfaces
