module

public import TopComb.VoronoiDiagrams.ManyVertices

/-!
# Chapter 5: The number of the faces of a Voronoi diagram

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.7, pp. 116 and 119.

`diagramFaces (voronoiRegion p)` is the set of the nonempty faces of the regions of the Voronoi
diagram of the points `p_i`; a face that belongs to several regions is counted once. The number
`⌈d/2⌉` is written as `(d + 1) / 2`.
-/

public section

open Set TopComb TopComb.VoronoiDiagrams

namespace LecturesOnDiscreteGeometry

variable {ι : Type*} [Finite ι]

/-- **Corollary 5.7.4** (p. 119). The Voronoi diagram of `n ≥ 1` points in `ℝ^d` has at most
`2^(d+2) C(n + d + 2, ⌈d/2⌉)` faces, and this number is at most `C_d n^⌈d/2⌉` with
`C_d = 2^(d+2) (d + 3)^⌈d/2⌉`. -/
theorem corollary_5_7_4 [Nonempty ι] {d : ℕ} (p : ι → EuclideanSpace ℝ (Fin d)) :
    (diagramFaces (voronoiRegion p)).ncard ≤
      2 ^ (d + 2) * (Nat.card ι + d + 2).choose ((d + 1) / 2) ∧
    (diagramFaces (voronoiRegion p)).ncard ≤
      2 ^ (d + 2) * (d + 3) ^ ((d + 1) / 2) * Nat.card ι ^ ((d + 1) / 2) := by
  have h1 := ncard_faces_voronoiRegion_le p
  have h2 := ncard_faces_voronoiRegion_le_pow p
  rw [finrank_euclideanSpace_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- **Voronoi diagrams in the plane** (p. 116). The Voronoi diagram of `n` points in the plane has
at most `16 (n + 4)` regions, edges and vertices together. -/
theorem page_116_plane (p : ι → EuclideanSpace ℝ (Fin 2)) :
    (diagramFaces (voronoiRegion p)).ncard ≤ 16 * (Nat.card ι + 4) := by
  have h := ncard_faces_voronoiRegion_le p
  rw [finrank_euclideanSpace_fin] at h
  simpa using h

/-- **The order of magnitude is attained** (p. 119). For all `d ≥ 1` and `n ≥ d + 1` there are `n`
different points in `ℝ^d` whose Voronoi diagram has at least `c_d n^⌈d/2⌉` vertices, with
`c_d = (4 (d + 1))^(-⌈d/2⌉)`. A vertex is a point `x` such that `{x}` is a face. -/
theorem page_119_lower_bound {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective p ∧
      ((n : ℝ) / (4 * (d + 1))) ^ ((d + 1) / 2) ≤
        {x | {x} ∈ diagramFaces (voronoiRegion p)}.ncard :=
  exists_many_vertices hd hn

end LecturesOnDiscreteGeometry
