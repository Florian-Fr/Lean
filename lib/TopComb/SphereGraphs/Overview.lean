module

public import TopComb.SphereGraphs.ConsecutiveColors
public import TopComb.SphereGraphs.OrientableMatroids

/-!
# Graphs on the sphere and oriented matroids of rank three

This folder contains consequences of Euler's formula for the sphere that use double counting.

For an oriented matroid of rank three, whose cells form a sphere of dimension two:

* `TopComb.OrientedMatroid.card_level_add`: Euler's formula for the numbers of the cells;
* `TopComb.OrientedMatroid.sum_numPoints_add_three_le`: **Melchior's inequality** for the numbers of
  points of the lines;
* `TopComb.OrientedMatroid.three_le_card_lines_two`: at least three lines have exactly two points;
* `TopComb.OrientedMatroid.exists_isLine_monochromatic`: if the points have two colours, then the
  points of some line have the same colour.

For orientable matroids and for affine spaces over an ordered field:

* `TopComb.IsOrientableMatroid.three_le_ncard_lines_two`,
  `TopComb.IsOrientableMatroid.exists_isFlat_monochromatic`;
* `TopComb.sylvester_gallai`: **the Sylvester–Gallai theorem**;
* `TopComb.exists_monochromatic_line`: the form with two colours.

For a finite simple graph drawn in the plane with arbitrary continuous arcs:

* `TopComb.GraphDrawing.exists_consecutive`: if the edges have two colours, then around some vertex
  the edges of each colour are consecutive;
* `TopComb.GraphDrawing.closure_inter_arc_nonempty`: a region that borders an edge borders it near
  both ends.

A vertex with at most five neighbours is in `TopComb.IsPlanarGraph.exists_neighborSet_le_five`.

## Example

The three points `(0, 0)`, `(1, 0)`, `(0, 1)` of the rational plane are not all on a line, and each
of the three lines through two of them contains exactly two of the points.
-/

@[expose] public section

namespace TopComb

/-- The three points of the example are not all on a line. -/
theorem not_collinear_triangle : ¬Collinear ℚ ({(0, 0), (1, 0), (0, 1)} : Set (ℚ × ℚ)) := by
  rw [collinear_iff_of_mem (p₀ := (0, 0)) (by simp)]
  rintro ⟨⟨a, b⟩, h⟩
  obtain ⟨r, hr⟩ := h (1, 0) (by simp)
  obtain ⟨s, hs⟩ := h (0, 1) (by simp)
  simp only [vadd_eq_add, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero,
    Prod.mk.injEq] at hr hs
  have h1 : r ≠ 0 := by rintro rfl; simp at hr
  have h2 : b = 0 := (mul_eq_zero.1 hr.2.symm).resolve_left h1
  simp [h2] at hs

/-- A line through exactly two of the three points. -/
example : ∃ p ∈ ({(0, 0), (1, 0), (0, 1)} : Set (ℚ × ℚ)),
    ∃ q ∈ ({(0, 0), (1, 0), (0, 1)} : Set (ℚ × ℚ)), p ≠ q ∧
      ∀ x ∈ ({(0, 0), (1, 0), (0, 1)} : Set (ℚ × ℚ)), x ∈ line[ℚ, p, q] → x = p ∨ x = q :=
  sylvester_gallai (Set.toFinite _) not_collinear_triangle

end TopComb
