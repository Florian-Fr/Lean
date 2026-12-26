module

public import TopComb.FlatQuadrangles.AxesProduct
public import TopComb.FlatQuadrangles.Boundary
public import TopComb.FlatQuadrangles.NegativeCurvature

/-!
# Flat quadrangles and axes of isometries in CAT(0) spaces: overview

**Quadrangles.** The angle at `a` of the shortest paths from `a` to `b` and `d` is
`TopComb.NormalBalls.vertexAngle a b d`.

* `IsNormalRegion.angle_sum_quadrangle_le`: the sum of the angles of a quadrangle in a CAT(0) space,
  or in a normal region of curvature at most `0`, is at most `2π`.
* `exists_flatQuadrangle`, `IsNormalRegion.exists_flatQuadrangle`: if the sum is `2π`, then the
  quadrangle bounds a convex set isometric to a convex quadrangle in the Euclidean plane.
* `frontier_convexHull_quadrangle`, `image_frontier_quadrangle`: the boundary of a convex quadrangle
  in the plane is the union of its sides, and its image is the union of the shortest paths between
  consecutive vertices.
* `dist_eq_of_mem_quadrangle`: a map from an inner product space to a CAT(0) space that preserves
  the distances in the triangles `a b c` and `a c d` and the distance of `b` and `d` preserves all
  distances in the quadrangle.
* `collinear_of_dist_eq`, `angle_sum_quadrangle_lt`: in curvature at most `κ < 0` there are no flat
  convex sets except those in a line, and the sum of the angles of a quadrangle is less than `2π` if
  the angle at one vertex is neither `0` nor `π`.

**Axes.** An axis of a map `g` with translation length `l` is a line `γ` with `g (γ t) = γ (t + l)`
(`IsAxis g l γ`).

* `IsAxis.exists_flatStrip`, `IsAxis.exists_flatStrip_of_commute`: two axes of an isometry bound a
  flat strip, and so do an axis of `g` and its image under an isometry that commutes with `g`.
* `exists_isAxis_of_isMinOn`, `IsAxis.axesSet_eq`: the points where the displacement of an isometry
  has a positive minimum are the points of the axes.
* `axesSplitting`, `IsAxis.exists_isometryEquiv_prod`: the union of the axes is a product `ℝ × Y`,
  where `Y` is convex and closed, and the isometry is a translation of the first factor.
* `exists_isometryEquiv_of_commute`: the isometries that commute with `g` act on this product.
* `IsAxis.exists_translation_of_commute`: in curvature at most `κ < 0` they are translations of the
  axis.

The flat strip theorem and the product decomposition for all lines parallel to a given line are in
`TopComb.FlatStrips.Overview`.

**Examples** at the end: a quadrangle with four angles of at least `π / 2` in a CAT(0) space is a
flat rectangle (`rectangle_of_pi_div_two_le`), which is the step from quadrangles to flat strips in
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorem 9.2.29; and all
points of an inner product space are on axes of a translation (`axesSet_translation`).
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.NormalBalls

namespace TopComb.FlatQuadrangles

/-- In a plane quadrangle with four right angles opposite sides have the same length. -/
private theorem dist_eq_of_right_angles {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b c d : V} (ha : EuclideanGeometry.angle b a d = π / 2)
    (hb : EuclideanGeometry.angle a b c = π / 2) (hc : EuclideanGeometry.angle b c d = π / 2)
    (hd : EuclideanGeometry.angle a d c = π / 2) : dist a b = dist c d := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at *
  obtain ⟨u, rfl⟩ : ∃ u, b = a + u := ⟨b - a, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, d = a + v := ⟨d - a, by abel⟩
  obtain ⟨w, rfl⟩ : ∃ w, c = a + w := ⟨c - a, by abel⟩
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  simp only [vsub_eq_sub, dist_eq_norm, add_sub_add_left_eq_sub, add_sub_cancel_left,
    sub_add_cancel_left, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_neg_left, inner_neg_right, neg_neg] at *
  rw [real_inner_comm w u, real_inner_comm w v] at *
  linarith

/-- **Example: flat rectangles.** If all four angles of a quadrangle in a CAT(0) space are at least
`π / 2`, then they are equal to `π / 2`, and opposite sides have the same length. By
`exists_flatQuadrangle` the quadrangle bounds a flat rectangle. -/
theorem rectangle_of_pi_div_two_le {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {a b c d : X}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (ha : π / 2 ≤ vertexAngle a b d)
    (hb : π / 2 ≤ vertexAngle b a c) (hc : π / 2 ≤ vertexAngle c b d)
    (hd : π / 2 ≤ vertexAngle d a c) :
    (vertexAngle a b d = π / 2 ∧ vertexAngle b a c = π / 2 ∧ vertexAngle c b d = π / 2 ∧
      vertexAngle d a c = π / 2) ∧ dist a b = dist c d ∧ dist b c = dist d a := by
  obtain ⟨h, a', b', c', d', f, -, hf, -, ⟨fa, fb, fc, fd⟩, h1, h2, h3, h4⟩ :=
    exists_flatQuadrangle hab hbc hcd hda (by linarith)
  have e1 : vertexAngle a b d = π / 2 := by linarith
  have e2 : vertexAngle b a c = π / 2 := by linarith
  have e3 : vertexAngle c b d = π / 2 := by linarith
  have e4 : vertexAngle d a c = π / 2 := by linarith
  have e {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ({a', b', c', d'} : Set _))
      (hy : y ∈ ({a', b', c', d'} : Set _)) : dist (f x) (f y) = dist x y :=
    hf x (subset_convexHull ℝ _ hx) y (subset_convexHull ℝ _ hy)
  refine ⟨⟨e1, e2, e3, e4⟩, ?_, ?_⟩
  · rw [← fa, ← fb, ← fc, ← fd, e (by simp) (by simp), e (by simp) (by simp)]
    exact dist_eq_of_right_angles (h1 ▸ e1) (h2 ▸ e2) (h3 ▸ e3) (h4 ▸ e4)
  · rw [← fa, ← fb, ← fc, ← fd, e (by simp) (by simp), e (by simp) (by simp)]
    exact dist_eq_of_right_angles ((EuclideanGeometry.angle_comm _ _ _).trans (h2 ▸ e2)) (h3 ▸ e3)
      ((EuclideanGeometry.angle_comm _ _ _).trans (h4 ▸ e4)) (h1 ▸ e1)

/-- **Example: translations.** Every point of an inner product space is on an axis of the
translation by a vector `v ≠ 0`, with translation length `‖v‖`. -/
theorem axesSet_translation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : V}
    (hv : v ≠ 0) : axesSet (fun x => x + v) ‖v‖ = univ := by
  have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine eq_univ_of_forall fun x => ⟨fun t => x + (t / ‖v‖) • v, ⟨Isometry.of_dist_eq fun s t => ?_,
    fun t => ?_⟩, 0, by simp⟩
  · rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← sub_div, norm_div, norm_norm,
      div_mul_cancel₀ _ h0, Real.dist_eq, Real.norm_eq_abs]
  · rw [add_div, div_self h0, add_smul, one_smul, add_assoc]

end TopComb.FlatQuadrangles
