module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.PlaneSegments.SegmentZones

/-!
# Chapter 6: Arrangements of segments in the plane

J. Matoušek, *Lectures on Discrete Geometry*, Sections 6.2 and 6.4, pp. 130 and 150.

The segments are `segments a b i = segment ℝ (a i) (b i)`, for arbitrary points `a_1, …, a_n` and
`b_1, …, b_n` of the plane: they may overlap, have common ends, and consist of one point. The faces
of the arrangement are the connected components of the classes of points that lie in the same
segments, `SetArrangement.faces`, as on p. 130 for arbitrary sets. The set `SetArrangement.cells A`
consists of the faces that are disjoint from all segments, and `SetArrangement.boundaryFaces A C` of
the faces that are contained in the boundary of `C`; these are the vertices and edges on the
boundary of the cell `C`, and their number is the complexity of `C`. The set
`SetArrangement.zone A g` consists of the faces that are contained in the closure of a cell that
meets `g`.
-/

public section

open TopComb TopComb.SegmentArrangement

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

private theorem finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin

/-- **The arrangement of `n` segments in the plane** (p. 130). The cells are the connected
components of the plane without the segments, and a point that is the only common point of two of
the segments is a vertex. There are at most `4 n ^ 2 + 3 n + 1` faces of all dimensions together,
and at most `C(n, 2) + n + 1` of them are cells. -/
theorem page_130_segments (a b : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (∀ C, C ∈ SetArrangement.cells (segments a b) ↔ ∃ x ∈ (⋃ i, segment ℝ (a i) (b i))ᶜ,
      C = connectedComponentIn (⋃ i, segment ℝ (a i) (b i))ᶜ x) ∧
    (∀ i j v, segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) = {v} →
      {v} ∈ SetArrangement.faces (segments a b)) ∧
    (SetArrangement.faces (segments a b)).Finite ∧
    (SetArrangement.faces (segments a b)).ncard ≤ 4 * n ^ 2 + 3 * n + 1 ∧
    (SetArrangement.cells (segments a b)).ncard ≤ n.choose 2 + n + 1 := by
  have h1 := ncard_faces_le finrank_plane a b
  have h2 := ncard_cells_le finrank_plane a b
  rw [Fintype.card_fin] at h1 h2
  refine ⟨fun C => SetArrangement.mem_cells_iff, fun i j v h => ⟨v, ?_⟩, h1.1, h1.2, h2⟩
  have hv : v ∈ segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) := h.ge rfl
  refine Set.Subset.antisymm (fun w hw => ?_)
    (Set.singleton_subset_iff.2 SetArrangement.mem_face_self)
  have hw' := SetArrangement.face_subset hw
  exact h.le ⟨(hw' i).2 hv.1, (hw' j).2 hv.2⟩

/-- **The zone of a segment and single cells** (p. 150). Let `K(n)` be the maximal number of
vertices and edges on the boundary of a cell in an arrangement of `n` segments, `maxCellComplexity`.
The zone of a segment in an arrangement of `n` segments has at most `K(2 n)` vertices and edges. The
zone of a point `x` of a cell, as a degenerate segment, has the vertices and edges on the boundary
of this cell. So the maximal number of vertices and edges in a zone is between `K(n)` and `K(2 n)`.
-/
theorem page_150_zone_of_segment (a b : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (∀ c d : EuclideanSpace ℝ (Fin 2),
      (SetArrangement.zone (segments a b) (segment ℝ c d) \
          SetArrangement.cells (segments a b)).Finite ∧
        (SetArrangement.zone (segments a b) (segment ℝ c d) \
          SetArrangement.cells (segments a b)).ncard ≤
            maxCellComplexity (EuclideanSpace ℝ (Fin 2)) (2 * n)) ∧
    (∀ C ∈ SetArrangement.cells (segments a b), ∀ x ∈ C,
      SetArrangement.zone (segments a b) (segment ℝ x x) \ SetArrangement.cells (segments a b) =
        SetArrangement.boundaryFaces (segments a b) C) ∧
    maxCellComplexity (EuclideanSpace ℝ (Fin 2)) n ≤
      maxZoneComplexity (EuclideanSpace ℝ (Fin 2)) n ∧
    maxZoneComplexity (EuclideanSpace ℝ (Fin 2)) n ≤
      maxCellComplexity (EuclideanSpace ℝ (Fin 2)) (2 * n) := by
  refine ⟨fun c d => ⟨(ncard_faces_le finrank_plane a b).1.subset fun F hF => hF.1.1, ?_⟩,
    fun C hC x hx => zone_segment_self_sdiff_cells hC hx,
    maxCellComplexity_le_maxZoneComplexity finrank_plane n,
    maxZoneComplexity_le_maxCellComplexity finrank_plane n⟩
  have h := ncard_zone_le finrank_plane a b c d
  rwa [Fintype.card_fin] at h

end LecturesOnDiscreteGeometry
