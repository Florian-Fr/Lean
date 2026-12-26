module

public import TopComb.OrdinaryPoints.PointConfigurations
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The number of lines with exactly two points

A set of `n` points in the plane that are not all on a line has at least `3 n / 7` lines with
exactly two of the points (L. M. Kelly, W. O. J. Moser), and at least `6 n / 13` such lines if
`n ≠ 7` (J. Csima, E. T. Sawyer). Both statements hold more generally for arrangements of
pseudolines and for simple orientable matroids of rank three.

* `TopComb.OrdinaryPoints.SignSystems`: arrangements of pseudolines, by the sign vectors of their
  vertices; the order of the vertices on a line.
* `TopComb.OrdinaryPoints.Search`: a vertex whose lines have no further vertices on one side.
* `TopComb.OrdinaryPoints.AttachedVertices`: a line with no ordinary vertex has three attached
  ordinary vertices, and a line with one ordinary vertex has two.
* `TopComb.OrdinaryPoints.BadLines`, `TopComb.OrdinaryPoints.SquareLines`: lines with two ordinary
  vertices and no attached ones; two of them have an ordinary common vertex only if there are seven
  lines.
* `TopComb.OrdinaryPoints.Count`: the two bounds for arrangements of pseudolines.
* `TopComb.OrdinaryPoints.OrientableMatroids`: `IsOrientableMatroid.kelly_moser`,
  `IsOrientableMatroid.csima_sawyer`.
* `TopComb.OrdinaryPoints.PointConfigurations`: `TopComb.kelly_moser`, `TopComb.csima_sawyer` for
  finite sets of points in a plane over an ordered field.

This file contains the example of Kelly and Moser with seven points and three such lines: the
vertices of a triangle, the midpoints of its sides and its centroid. It shows that the first bound
is attained, and that the condition `n ≠ 7` in the second one is needed.

* `OrdinaryPoints.exists_seven_points`: the example in the real plane.
* `OrdinaryPoints.exists_matroid_seven`: the matroid of the example.
-/

@[expose] public section

namespace TopComb.OrdinaryPoints

open Set

/-- The coordinates of the seven points. -/
private def coord : Fin 7 → ℤ × ℤ := ![(0, 0), (6, 0), (0, 6), (3, 0), (0, 3), (3, 3), (2, 2)]

/-- The seven points. -/
private noncomputable def point (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((coord i).1 : ℝ), ((coord i).2 : ℝ)]

private theorem point_injective : Function.Injective point := fun i j h => by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_inj] at h0 h1
  have key : ∀ i j, (coord i).1 = (coord j).1 → (coord i).2 = (coord j).2 → i = j := by decide
  exact key i j h0 h1

/-- The determinant of three points. -/
private def det (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private theorem mem_line_iff_det {i j k : Fin 7} (hij : i ≠ j) :
    point k ∈ line[ℝ, point i, point j] ↔ det (coord i) (coord j) (coord k) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, h⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [point, AffineMap.lineMap_apply] at h0 h1
    have h2 : ((det (coord i) (coord j) (coord k) : ℤ) : ℝ) = 0 := by
      simp only [det]
      push_cast
      rw [← h0, ← h1]
      ring
    exact_mod_cast h2
  · intro h
    have h2 : ((det (coord i) (coord j) (coord k) : ℤ) : ℝ) = 0 := by exact_mod_cast h
    simp only [det] at h2
    push_cast at h2
    by_cases h3 : (coord j).1 = (coord i).1
    · have h4 : ((coord j).2 : ℝ) - (coord i).2 ≠ 0 := fun h4 => hij (point_injective (by
        have h5 : (coord j).2 = (coord i).2 := by exact_mod_cast sub_eq_zero.1 h4
        simp [point, h3, h5]))
      refine ⟨((coord k).2 - (coord i).2) / ((coord j).2 - (coord i).2), ?_⟩
      ext e
      fin_cases e
      · simp only [point, AffineMap.lineMap_apply]
        simp only [h3, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, h4, false_or] at h2
        simp only [Fin.zero_eta, Matrix.cons_val_zero, h3]
        simp
        exact_mod_cast (sub_eq_zero.1 h2).symm
      · simp [point, AffineMap.lineMap_apply]
        field_simp
        ring
    · have h4 : ((coord j).1 : ℝ) - (coord i).1 ≠ 0 := fun h4 =>
        h3 (by exact_mod_cast sub_eq_zero.1 h4)
      refine ⟨((coord k).1 - (coord i).1) / ((coord j).1 - (coord i).1), ?_⟩
      ext e
      fin_cases e
      · simp [point, AffineMap.lineMap_apply]
        field_simp
        ring
      · simp [point, AffineMap.lineMap_apply]
        field_simp
        linarith

/-- **Seven points with three ordinary lines.** The condition `n ≠ 7` in `TopComb.csima_sawyer` is
needed: there are seven points in the real plane, not all on a line, such that only three lines
contain exactly two of them. -/
theorem exists_seven_points : ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧ S.ncard = 7 ∧
    ¬Collinear ℝ S ∧ {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      Module.finrank ℝ L.direction = 1 ∧ ((L : Set _) ∩ S).ncard = 2}.ncard = 3 := by
  have hf : (range point).Finite := finite_range point
  have hcard : (range point).ncard = 7 := by
    rw [← image_univ, ncard_image_of_injective _ point_injective, ncard_univ, Nat.card_fin]
  have hcol : ¬Collinear ℝ (range point) := fun h => by
    have h1 := h.mem_affineSpan_of_mem_of_ne (mem_range_self 0) (mem_range_self 1)
      (mem_range_self 2) (point_injective.ne (by decide))
    rw [mem_line_iff_det (by decide)] at h1
    exact absurd h1 (by decide)
  refine ⟨range point, hf, hcard, hcol, le_antisymm ?_ ?_⟩
  · have h1 : {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
        Module.finrank ℝ L.direction = 1 ∧ ((L : Set _) ∩ range point).ncard = 2} ⊆
        {line[ℝ, point 3, point 4], line[ℝ, point 3, point 5], line[ℝ, point 4, point 5]} := by
      intro L hL
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij, rfl, h2⟩ := mem_ordinaryLines_iff.1 hL
      have hij' : i ≠ j := fun h => hij (h ▸ rfl)
      have key : ∀ i j, i ≠ j → (∃ k, k ≠ i ∧ k ≠ j ∧ det (coord i) (coord j) (coord k) = 0) ∨
          (i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3) ∨ (i = 3 ∧ j = 5 ∨ i = 5 ∧ j = 3) ∨
          (i = 4 ∧ j = 5 ∨ i = 5 ∧ j = 4) := by decide
      rcases key i j hij' with ⟨k, h3, h4, h5⟩ | h3 | h3 | h3
      · exact ((h2 _ (mem_range_self k) ((mem_line_iff_det hij').2 h5)).elim
          (fun h => h3 (point_injective h)) fun h => h4 (point_injective h)).elim
      all_goals
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [pair_comm (point 4) (point 3), pair_comm (point 5)]
    refine (ncard_le_ncard h1 (by simp)).trans ?_
    exact (ncard_insert_le _ _).trans (Nat.succ_le_succ
      ((ncard_insert_le _ _).trans (by rw [ncard_singleton])))
  · have h1 := kelly_moser hf (coplanar_of_finrank_eq_two _ finrank_euclideanSpace_fin) hcol
    rw [hcard] at h1
    omega

/-- **The matroid with seven points and three two-point lines.** The condition on the number of
points in `TopComb.IsOrientableMatroid.csima_sawyer` is needed. -/
theorem exists_matroid_seven : ∃ (α : Type) (N : Matroid α), IsOrientableMatroid N ∧
    N.eRank = 3 ∧ (∀ C, N.IsCircuit C → 3 ≤ C.ncard) ∧ N.E.ncard = 7 ∧
    {L | N.IsFlat L ∧ N.eRk L = 2 ∧ L.ncard = 2}.ncard = 3 := by
  obtain ⟨S, hf, hcard, hcol, h3⟩ := exists_seven_points
  have := hf.to_subtype
  obtain ⟨M, hM, h0, h1, h2⟩ :=
    exists_orientedMatroid (coplanar_of_finrank_eq_two S finrank_euclideanSpace_fin) hcol
  refine ⟨S, M.toMatroid, M.isOrientableMatroid_toMatroid, ?_, fun C hC => ?_, ?_, ?_⟩
  · have h4 := M.coe_rk univ
    rw [M.rk_univ, hM] at h4
    rw [Matroid.eRank_def, M.ground_toMatroid, ← h4]
    rfl
  · by_contra! h4
    have h5 : C.ncard ≠ 0 := fun h5 => hC.nonempty.ne_empty ((ncard_eq_zero (toFinite C)).1 h5)
    obtain h6 | h6 : C.ncard = 1 ∨ C.ncard = 2 := by omega
    · obtain ⟨e, rfl⟩ := ncard_eq_one.1 h6
      exact h0 e (Matroid.singleton_isCircuit.1 hC)
    · obtain ⟨e, f, hef, rfl⟩ := ncard_eq_two.1 h6
      have h7 := hC.mem_closure_sdiff_singleton_of_mem (mem_insert e _)
      rw [insert_sdiff_of_mem _ (mem_singleton e), sdiff_singleton_eq_self (by simpa using hef),
        h1] at h7
      exact hef h7
  · rw [M.ground_toMatroid, ncard_univ, Nat.card_coe_set_eq, hcard]
  · rw [← h3, ← ordinaryLines, ← h2]
    congr 1
    ext L
    simp only [mem_ofPred_eq, OrientedMatroid.IsLine, ← M.coe_rk, and_assoc]
    norm_cast

end TopComb.OrdinaryPoints
