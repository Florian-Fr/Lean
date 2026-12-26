module

public import TopComb.OrdinaryPoints.Overview

/-!
# Section 7: the number of lines with exactly two points

A. Björner, *Topological methods*, Section 7, p. 1837, after Theorem 7.2.

The chapter states the theorem of J. Csima and E. T. Sawyer (1993) for all simple orientable
matroids of rank three. Here it has the condition that the number of points is not seven, which is
needed (`TopologicalMethods.section_7_seven_points`). For seven points the theorem of L. M. Kelly
and W. O. J. Moser (1958) gives three lines.

As in `TopologicalMethods.theorem_7_2_i`, a matroid is simple if every circuit has at least three
elements, the points are the elements, and the lines are the flats of rank two.
-/

public section

open TopComb Set

namespace TopologicalMethods

variable {α : Type*} {M : Matroid α}

/-- **Section 7, the theorem of Csima and Sawyer** (p. 1837). A simple orientable matroid of rank
three with point set `E`, `|E| ≠ 7`, has at least `6 / 13 * |E|` lines with exactly two points. -/
theorem section_7_csima_sawyer (hM : IsOrientableMatroid M) (hr : M.eRank = 3)
    (hs : ∀ C, M.IsCircuit C → 3 ≤ C.ncard) (h7 : M.E.ncard ≠ 7) :
    (6 / 13 : ℚ) * M.E.ncard ≤ {L | M.IsFlat L ∧ M.eRk L = 2 ∧ L.ncard = 2}.ncard := by
  have h : (6 * M.E.ncard : ℚ) ≤ 13 * {L | M.IsFlat L ∧ M.eRk L = 2 ∧ L.ncard = 2}.ncard := by
    exact_mod_cast hM.csima_sawyer hr hs h7
  linarith

/-- **Section 7, the theorem of Kelly and Moser.** A simple orientable matroid of rank three with
point set `E` has at least `3 / 7 * |E|` lines with exactly two points. This includes the case
`|E| = 7`. -/
theorem section_7_kelly_moser (hM : IsOrientableMatroid M) (hr : M.eRank = 3)
    (hs : ∀ C, M.IsCircuit C → 3 ≤ C.ncard) :
    (3 / 7 : ℚ) * M.E.ncard ≤ {L | M.IsFlat L ∧ M.eRk L = 2 ∧ L.ncard = 2}.ncard := by
  have h : (3 * M.E.ncard : ℚ) ≤ 7 * {L | M.IsFlat L ∧ M.eRk L = 2 ∧ L.ncard = 2}.ncard := by
    exact_mod_cast hM.kelly_moser hr hs
  linarith

/-- **Section 7, the condition on the number of points.** There is a simple orientable matroid of
rank three with seven points and only three lines with exactly two points. Since
`3 < 6 / 13 * 7`, the condition `|E| ≠ 7` in `section_7_csima_sawyer` is needed. -/
theorem section_7_seven_points : ∃ (α : Type) (M : Matroid α), IsOrientableMatroid M ∧
    M.eRank = 3 ∧ (∀ C, M.IsCircuit C → 3 ≤ C.ncard) ∧ M.E.ncard = 7 ∧
    {L | M.IsFlat L ∧ M.eRk L = 2 ∧ L.ncard = 2}.ncard = 3 :=
  OrdinaryPoints.exists_matroid_seven

/-- **Section 7, the theorem of Csima and Sawyer for points in the plane** (p. 1837). Let `S` be a
finite set of points in the real plane that are not all on a line, `|S| ≠ 7`. Then at least
`6 / 13 * |S|` lines contain exactly two points of `S`. -/
theorem section_7_csima_sawyer_plane {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite)
    (h : ¬Collinear ℝ S) (h7 : S.ncard ≠ 7) :
    (6 / 13 : ℚ) * S.ncard ≤ {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      Module.finrank ℝ L.direction = 1 ∧ ((L : Set _) ∩ S).ncard = 2}.ncard := by
  have h1 := csima_sawyer hS (coplanar_of_finrank_eq_two S finrank_euclideanSpace_fin) h h7
  have h2 : (6 * S.ncard : ℚ) ≤ 13 * {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      Module.finrank ℝ L.direction = 1 ∧ ((L : Set _) ∩ S).ncard = 2}.ncard := by
    exact_mod_cast h1
  linarith

/-- **Section 7, the theorem of Kelly and Moser for points in the plane.** Let `S` be a finite set
of points in the real plane that are not all on a line. Then at least `3 / 7 * |S|` lines contain
exactly two points of `S`. -/
theorem section_7_kelly_moser_plane {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite)
    (h : ¬Collinear ℝ S) :
    (3 / 7 : ℚ) * S.ncard ≤ {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      Module.finrank ℝ L.direction = 1 ∧ ((L : Set _) ∩ S).ncard = 2}.ncard := by
  have h1 := kelly_moser hS (coplanar_of_finrank_eq_two S finrank_euclideanSpace_fin) h
  have h2 : (3 * S.ncard : ℚ) ≤ 7 * {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      Module.finrank ℝ L.direction = 1 ∧ ((L : Set _) ∩ S).ncard = 2}.ncard := by
    exact_mod_cast h1
  linarith

/-- **Section 7, seven points in the plane** with only three lines that contain exactly two of them:
the vertices of a triangle, the midpoints of its sides and its centroid. -/
theorem section_7_seven_points_plane : ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧
    S.ncard = 7 ∧ ¬Collinear ℝ S ∧ {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      Module.finrank ℝ L.direction = 1 ∧ ((L : Set _) ∩ S).ncard = 2}.ncard = 3 :=
  OrdinaryPoints.exists_seven_points

end TopologicalMethods
