module

public import LecturesOnPolytopes.Lecture9.SecondaryPolytopes
public import TopComb.Polytopes.Dissections
public import TopComb.Subdivisions.ConvexPolygon

/-!
# Lecture 9: the associahedron as a secondary polytope

G. M. Ziegler, *Lectures on Polytopes*, pp. 305–306 with Example 9.11.

A complete bracketing of `m + 1` letters is given by a binary tree `t` with `m` nodes. The set
`chords t 0` consists of the chords `(i, j)` of the polygon with the vertices `0, …, m + 1` that
belong to the nodes; the root belongs to the side `(0, m + 1)`. A triangulation of the polygon is a
set of `m` pairwise noncrossing chords, where the side `(0, m + 1)` is counted as a chord and the
other sides are not; this number is the largest possible one.
-/

public section

open MeasureTheory Module TopComb.Polytopes TopComb.Subdivisions

namespace LecturesOnPolytopes

/-- **Bracketings and triangulations** (p. 305). The complete bracketings of `m + 1` letters are in
bijection with the triangulations of the `(m + 2)`-gon. -/
theorem page_305_bracketings (m : ℕ) :
    Set.BijOn (fun t : BinaryTree Unit => chords t 0) {t | t.numNodes = m}
      {N | (∀ p ∈ N, p.1 + 2 ≤ p.2 ∧ p.2 ≤ m + 1) ∧ (∀ p ∈ N, ∀ q ∈ N, ¬Crosses p q) ∧
        N.card = m} := by
  refine ⟨fun t ht => ?_, (chords_injective 0).injOn, fun N ⟨h1, h2, h3⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := isChordSet_chords t 0
    rw [show t.numNodes = m from ht, zero_add] at h1
    exact ⟨fun p hp => (h1.le p hp).2, h1.noncrossing, h2.trans ht⟩
  · obtain ⟨t, ht, h⟩ := exists_chords_eq (a := 0) (b := m + 1)
      ⟨fun p hp => ⟨Nat.zero_le _, h1 p hp⟩, h2⟩ (Nat.succ_pos m) (by omega)
    exact ⟨t, by simpa using ht, h⟩

/-- **The number of the triangulations** (addition to p. 305). For `m ≥ 1` the number of the sets of
`m - 1` pairwise noncrossing diagonals of the `(m + 2)`-gon is the Catalan number `C_m`. -/
theorem page_305_count {m : ℕ} (hm : 1 ≤ m) :
    {N : Finset (Diagonal (m + 2)) | IsDissection N ∧ N.card = m - 1}.ncard = catalan m :=
  ncard_triangulations hm

/-- **Example 9.11, the polygon** (p. 306). The points `(i, i ^ 2)` for `0 ≤ i ≤ m + 1` are the
vertices of a convex polygon, in this order. -/
theorem example_9_11_polygon (m : ℕ) :
    IsConvexPolygon fun i : Fin (m + 2) => (!₂[(i : ℝ), (i : ℝ) ^ 2] : EuclideanSpace ℝ (Fin 2)) :=
  isConvexPolygon_parabola m

variable (μ : Measure (EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] {m : ℕ}
  {a : Fin (m + 2) → EuclideanSpace ℝ (Fin 2)}

/-- **Example 9.11** (p. 306). The secondary polytope of a convex polygon with `m + 2 ≥ 3` vertices
is an associahedron: its poset of nonempty faces is that of the associahedron of Example 0.10. -/
theorem example_9_11 (ha : IsConvexPolygon a) (hm : 1 ≤ m) :
    Nonempty ({F : Set (Fin (m + 2) → ℝ) // F ∈ PaperLib.polytopeFaces (secondaryPolytope μ a)} ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (associahedron m)}) :=
  ⟨secondaryPolygonOrderIso μ ha hm⟩

open scoped Classical in
/-- **Example 9.11, vertices** (p. 306). The vertices of the secondary polytope of a convex polygon
are in bijection with all triangulations `T` of the polygon without additional vertices: the vertex
of `T` is the sum of the vectors `area(i, j, k) • (e_i + e_j + e_k)` over the triangles in `T`. -/
theorem example_9_11_vertices (ha : IsConvexPolygon a) (hm : 1 ≤ m) :
    Set.BijOn (fun T : Subdivision a => ∑ C with C ∈ T.cells ∧ C.card = 3,
        μ.real (convexHull ℝ (a '' (C : Set (Fin (m + 2))))) •
          ∑ i ∈ C, (Pi.single i 1 : Fin (m + 2) → ℝ))
      {T | T.IsTriangulation} ((secondaryPolytope μ a).extremePoints ℝ) := by
  have h := corollary_9_10 μ (ha.affineSpan_eq_top hm)
  rw [finrank_euclideanSpace_fin] at h
  have hset : {T : Subdivision a | T.IsRegular ∧ T.IsTriangulation} = {T | T.IsTriangulation} :=
    Set.ext fun T => and_iff_right (ha.isRegular hm T)
  rwa [hset] at h

end LecturesOnPolytopes
