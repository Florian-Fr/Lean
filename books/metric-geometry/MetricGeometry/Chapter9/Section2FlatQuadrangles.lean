module

public import TopComb.FlatQuadrangles.Overview

/-!
# Chapter 9, Section 2: quadrangles with angle sum `2π`

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 9.2.4, pp. 336–338:
Lemma 9.2.30, and additions to Theorems 9.2.29 and 9.2.31, which are in `Section2FlatStrips`.

A Hadamard space is a complete CAT(0) space (`TauCeti.IsCATZeroSpace`); completeness is not used
here. The angles of the quadrangle `abcd` are the angles between the shortest paths from a vertex to
the two neighbouring vertices: `vertexAngle a b d` is the angle at `a` (`definition_vertexAngle` in
Chapter 9, Section 1). Consecutive vertices are different.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.NormalBalls TopComb.SplittingTheorem
  TopComb.FlatStrips TopComb.FlatQuadrangles

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {a b c d : X}

/-- **Lemma 9.2.30** (p. 336): let the sum of the angles of a quadrangle `abcd` in a CAT(0) space be
at least `2π`. Then it is equal to `2π`, and there are a quadrangle `a'b'c'd'` in the Euclidean
plane and a map `f` from the plane to `X` such that

* `a'b'c'd'` is convex: its diagonals meet;
* `f` preserves the distances in the region bounded by `a'b'c'd'`, which is the convex hull of the
  vertices, and the image of this region is convex;
* `f` takes the vertices to the vertices, and the boundary of the region to the quadrangle `abcd`,
  the union of the shortest paths between consecutive vertices;
* the angles of `abcd` are those of `a'b'c'd'`. -/
theorem lemma_9_2_30 (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (h : 2 * π ≤ vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c) :
    vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c = 2 * π ∧
    ∃ (a' b' c' d' : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → X),
      (segment ℝ a' c' ∩ segment ℝ b' d').Nonempty ∧
      (∀ p ∈ convexHull ℝ {a', b', c', d'}, ∀ q ∈ convexHull ℝ {a', b', c', d'},
        dist (f p) (f q) = dist p q) ∧
      IsGeodConvex (f '' convexHull ℝ {a', b', c', d'}) ∧
      (f a' = a ∧ f b' = b ∧ f c' = c ∧ f d' = d) ∧
      frontier (convexHull ℝ {a', b', c', d'}) =
        segment ℝ a' b' ∪ segment ℝ b' c' ∪ (segment ℝ c' d' ∪ segment ℝ d' a') ∧
      f '' frontier (convexHull ℝ {a', b', c', d'}) =
        {m | dist a m + dist m b = dist a b} ∪ {m | dist b m + dist m c = dist b c} ∪
        ({m | dist c m + dist m d = dist c d} ∪ {m | dist d m + dist m a = dist d a}) ∧
      vertexAngle a b d = EuclideanGeometry.angle b' a' d' ∧
      vertexAngle b a c = EuclideanGeometry.angle a' b' c' ∧
      vertexAngle c b d = EuclideanGeometry.angle b' c' d' ∧
      vertexAngle d a c = EuclideanGeometry.angle a' d' c' := by
  obtain ⟨h1, a', b', c', d', f, hx, hf, hconv, ⟨fa, fb, fc, fd⟩, h2⟩ :=
    exists_flatQuadrangle hab hbc hcd hda h
  have ab : a' ≠ b' := fun h => hab (by rw [← fa, h, fb])
  have bc : b' ≠ c' := fun h => hbc (by rw [← fb, h, fc])
  have cd : c' ≠ d' := fun h => hcd (by rw [← fc, h, fd])
  have da : d' ≠ a' := fun h => hda (by rw [← fd, h, fa])
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h3 := image_frontier_quadrangle hV hx ab bc cd da hf
  rw [fa, fb, fc, fd] at h3
  exact ⟨h1, a', b', c', d', f, hx, hf, hconv, ⟨fa, fb, fc, fd⟩,
    frontier_convexHull_quadrangle hV hx ab bc cd da, h3, h2⟩

/-- **Lemma 9.2.30** (p. 336), the first part of the statement: the sum of the angles of a
quadrangle in a CAT(0) space is at most `2π`. -/
theorem lemma_9_2_30_sum_le (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c ≤ 2 * π :=
  (isNormalRegion_univ (κ := 0) (X := X) le_rfl).angle_sum_quadrangle_le (mem_univ a) (mem_univ b)
    (mem_univ c) (mem_univ d) hab hbc hcd hda

/-- **Proof of Theorem 9.2.29** (p. 337): a quadrangle whose angles are at least `π / 2` is
rectangular. Its angles are equal to `π / 2`, and opposite sides are equal. -/
theorem statement_9_2_29_rectangle (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (ha : π / 2 ≤ vertexAngle a b d) (hb : π / 2 ≤ vertexAngle b a c)
    (hc : π / 2 ≤ vertexAngle c b d) (hd : π / 2 ≤ vertexAngle d a c) :
    (vertexAngle a b d = π / 2 ∧ vertexAngle b a c = π / 2 ∧ vertexAngle c b d = π / 2 ∧
      vertexAngle d a c = π / 2) ∧ dist a b = dist c d ∧ dist b c = dist d a :=
  rectangle_of_pi_div_two_le hab hbc hcd hda ha hb hc hd

/-- **Theorem 9.2.31** (p. 337), for the union `Y` of all lines parallel to a line `γ` in a Hadamard
space: `Y` is convex and closed, and it is isometric to `ℝ × Z`, where `Z` is the set of the points
of `Y` whose nearest point on `γ` is `γ 0`, and is itself convex and closed. The point `(0, z)`
corresponds to `z`, and the lines `ℝ × {z}` correspond to lines parallel to `γ`. -/
theorem theorem_9_2_31_parallel_set [CompleteSpace X] {γ : ℝ → X} (hγ : Isometry γ) :
    ∃ Y Z : Set X, (∀ p, p ∈ Y ↔
        ∃ l : ℝ → X, Isometry l ∧ (∃ C, ∀ t, dist (γ t) (l t) ≤ C) ∧ p ∈ range l) ∧
      (∀ p, p ∈ Z ↔ p ∈ Y ∧ ∀ t, dist p (γ 0) ≤ dist p (γ t)) ∧
      IsGeodConvex Y ∧ IsClosed Y ∧ IsGeodConvex Z ∧ IsClosed Z ∧
      ∃ e : WithLp 2 (ℝ × Z) ≃ᵢ Y, (∀ z, (e (WithLp.toLp 2 (0, z)) : X) = z) ∧
        ∀ z, ∃ C, ∀ t, dist (γ t) (e (WithLp.toLp 2 (t, z))) ≤ C := by
  refine ⟨parallelSet γ, {x | x ∈ parallelSet γ ∧ footParam γ x = 0}, fun p => Iff.rfl,
    fun p => and_congr_right fun hp => footParam_eq_zero_iff hγ hp, isGeodConvex_parallelSet hγ,
    isClosed_parallelSet hγ, isGeodConvex_crossSection hγ, isClosed_crossSection hγ,
    parallelSetSplitting hγ, parallelSetSplitting_zero hγ,
    fun z => ⟨_, fun t => (dist_parallelSetSplitting hγ t z).le⟩⟩

end MetricGeometry
