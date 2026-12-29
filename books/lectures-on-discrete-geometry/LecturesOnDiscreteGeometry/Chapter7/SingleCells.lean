module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.PlaneSegments.SegmentZones

/-!
# Chapter 7: A single cell in an arrangement of segments

J. Matoušek, *Lectures on Discrete Geometry*, Sections 7.1 and 7.3, pp. 165 and 176–177.

The segments are `segments a b i = segment ℝ (a i) (b i)`, for arbitrary points `a_1, …, a_n` and
`b_1, …, b_n` of the plane, and a cell is a connected component of the complement of their union,
`SetArrangement.cells (segments a b)`. The faces of the arrangement are the connected components of
the classes of points that lie in the same segments. The faces that are contained in the boundary of
a cell `C` form the set `SetArrangement.boundaryFaces (segments a b) C`: the vertices are the faces
with one point, `SetArrangement.boundaryVertices`, and the edges are the other ones,
`SetArrangement.boundaryEdges`. The complexity of `C` is the number of all these faces. The number
`λ_3(n)` is `DavenportSchinzel.maxLength 3 n`, and `α` is `inverseAckermann`.
-/

public section

open Asymptotics Filter TopComb TopComb.SegmentArrangement

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

private theorem finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin

/-- **The edges and the vertices of a cell** (p. 165). A cell of `n` segments in the plane with `v`
vertices on the boundary has at most `3 (v + 2 n)` edges on the boundary. -/
theorem page_165_edges_of_cell (a b : Fin n → EuclideanSpace ℝ (Fin 2))
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ SetArrangement.cells (segments a b)) :
    (SetArrangement.boundaryFaces (segments a b) C).Finite ∧
      (SetArrangement.boundaryEdges (segments a b) C).ncard ≤
        3 * ((SetArrangement.boundaryVertices (segments a b) C).ncard + 2 * n) := by
  have h := ncard_boundaryEdges_le finrank_plane hC
  rw [Fintype.card_fin] at h
  exact ⟨(ncard_faces_le finrank_plane a b).1.subset fun F hF => hF.1, h⟩

/-- **Exercise 7.3.1 (c), a single cell** (p. 177). The boundary of a cell of `n` segments in the
plane has at most `3 λ_3(4 n) + 38 n` vertices and edges, and at most `2558 n α(n)`. The
segments are arbitrary, and the boundary of the cell need not be connected. -/
theorem exercise_7_3_1_c (a b : Fin n → EuclideanSpace ℝ (Fin 2))
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ SetArrangement.cells (segments a b)) :
    (SetArrangement.boundaryFaces (segments a b) C).Finite ∧
      (SetArrangement.boundaryFaces (segments a b) C).ncard ≤
        3 * DavenportSchinzel.maxLength 3 (4 * n) + 38 * n ∧
      (SetArrangement.boundaryFaces (segments a b) C).ncard ≤ 2558 * n * inverseAckermann n := by
  have h1 := ncard_boundaryFaces_le_maxLength finrank_plane hC
  have h2 := ncard_boundaryFaces_le finrank_plane hC
  rw [Fintype.card_fin] at h1 h2
  exact ⟨(ncard_faces_le finrank_plane a b).1.subset fun F hF => hF.1, h1, h2⟩

/-- **The complexity of a single cell** (p. 176), a theorem of Pollack, Sharir and Sifrony. The
maximal number of vertices and edges on the boundary of a cell of `n` segments in the plane is
`O(n α(n))`. -/
theorem page_176_single_cell :
    (fun n : ℕ => (maxCellComplexity (EuclideanSpace ℝ (Fin 2)) n : ℝ)) =O[atTop]
      fun n => (n : ℝ) * inverseAckermann n := by
  refine IsBigO.of_bound 2558 (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact_mod_cast maxCellComplexity_le finrank_plane n

end LecturesOnDiscreteGeometry
