module

public import TopComb.Polytopes.AssociahedronCoordinates

/-!
# The vectors of the triangulations of the polygon on the parabola

* `TopComb.Polytopes.triangulationVector p T`: the sum of the vectors
  `area(i, j, k) • (p i + p j + p k)` over the triangles `i < j < k` of a subdivision `T` of the
  polygon with the vertices `(i, i ^ 2)`, `0 ≤ i ≤ n`.
* `TopComb.Polytopes.triangulationVector_treeSubdivision`: for the triangulation given by a binary
  tree this is `treeVector p t 0`.
* `TopComb.Polytopes.bijOn_triangulationVector_extremePoints`: for affinely independent points `p i`
  the vectors of the triangulations are the vertices of `parabolaImage n p`.
* `TopComb.Polytopes.parabolaImage_subset_smul_convexHull`: after division by three times the area
  of the polygon, the polytope lies in the convex hull of the points `p i`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 9.11 and Proposition 9.12.
-/

@[expose] public section

namespace TopComb.Polytopes

open Finset MeasureTheory Convex TopComb.Subdivisions
open Set (range)
open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

open scoped Classical in
/-- The vector of a subdivision of the polygon with the vertices `(i, i ^ 2)`, `0 ≤ i ≤ n`: the sum
of `(j - i) (k - i) (k - j) / 2 • (p i + p j + p k)` over the triples `i < j < k` that are cells. -/
noncomputable def triangulationVector (p : ℕ → V) (T : Subdivision (parabolaPoints n)) : V :=
  ∑ x : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) with
      x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ {x.1, x.2.1, x.2.2} ∈ T.cells,
    (((x.2.1 : ℝ) - x.1) * (x.2.2 - x.1) * (x.2.2 - x.2.1) / 2) • (p x.1 + p x.2.1 + p x.2.2)

/-- The vector of the triangulation given by a tree. -/
theorem triangulationVector_treeSubdivision {m : ℕ} (hm : 1 ≤ m) (p : ℕ → V) {t : BinaryTree Unit}
    (ht : t.numNodes = m) :
    triangulationVector p (treeSubdivision (parabolaPoints (m + 1)) t) = treeVector p t 0 := by
  classical
  have ha := isConvexPolygon_parabolaPoints m
  rw [triangulationVector, treeVector]
  refine sum_nbij (fun x => ((x.1 : ℕ), (x.2.1 : ℕ), (x.2.2 : ℕ))) ?_ ?_ ?_ fun x _ => rfl
  · intro x hx
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hx
    exact (mem_treeSubdivision_iff ha hm ht h1 h2).1 h3
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
  · intro x hx
    have h1 := le_of_mem_triangles hx
    let i : Fin (m + 2) := ⟨x.1, by omega⟩
    let j : Fin (m + 2) := ⟨x.2.1, by omega⟩
    let k : Fin (m + 2) := ⟨x.2.2, by omega⟩
    have hij : i < j := h1.2.1
    have hjk : j < k := h1.2.2.1
    exact ⟨(i, j, k), mem_filter.2 ⟨mem_univ _, hij, hjk,
      (mem_treeSubdivision_iff ha hm ht hij hjk).2 hx⟩, rfl⟩

/-- Every triangulation of the polygon is given by a binary tree with `n - 1` nodes; the diagonals
of the triangulation are the chords of the tree. -/
theorem exists_tree_of_isTriangulation (hn : 2 ≤ n) (p : ℕ → V) {T : Subdivision (parabolaPoints n)}
    (hT : T.IsTriangulation) : ∃ t : BinaryTree Unit, t.numNodes + 1 = n ∧
      triangulationVector p T = treeVector p t 0 ∧
        ∀ i j : Fin (n + 1), (i : ℕ) + 2 ≤ j →
          ({i, j} ∈ T.cells ↔ ((i : ℕ), (j : ℕ)) ∈ chords t 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have ha := isConvexPolygon_parabolaPoints m
  obtain ⟨t, ht, rfl⟩ := exists_treeSubdivision_eq ha hm hT
  refine ⟨t, by omega, triangulationVector_treeSubdivision hm p ht, fun i j hij => ?_⟩
  rw [pair_mem_treeSubdivision_iff ha hm ht (Fin.lt_def.2 (by omega))]
  exact or_iff_right (by omega)

/-- **The vertices** of the polytope are the vectors of the triangulations, for affinely independent
points. -/
theorem bijOn_triangulationVector_extremePoints [FiniteDimensional ℝ V] (hn : 2 ≤ n) {p : ℕ → V}
    (hp : AffineIndependent ℝ fun i : Fin (n + 1) => p i) :
    Set.BijOn (triangulationVector p) {T : Subdivision (parabolaPoints n) | T.IsTriangulation}
      ((parabolaImage n p).extremePoints ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have ha := isConvexPolygon_parabolaPoints m
  have h1 := bijOn_gkzPoint_extremePoints volume (ha.affineSpan_eq_top hm) hp
  have h2 : {T : Subdivision (parabolaPoints (m + 1)) | T.IsRegular ∧ T.IsTriangulation} =
      {T | T.IsTriangulation} := Set.ext fun T => and_iff_right (ha.isRegular hm T)
  rw [h2] at h1
  refine h1.congr fun T hT => ?_
  obtain ⟨t, ht, rfl⟩ := exists_treeSubdivision_eq ha hm hT
  exact (gkzPoint_treeSubdivision hm p ht).trans (triangulationVector_treeSubdivision hm p ht).symm

/-- Linear maps commute with the construction. -/
theorem image_parabolaImage {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (hn : 2 ≤ n)
    (f : V →ₗ[ℝ] W) (p : ℕ → V) : f '' parabolaImage n p = parabolaImage n fun i => f (p i) := by
  rw [parabolaImage_eq_convexHull hn, parabolaImage_eq_convexHull hn, f.image_convexHull,
    Set.image_image]
  simp_rw [map_treeVector]

/-- Only the points `p 0, …, p n` matter. -/
theorem parabolaImage_congr {p q : ℕ → V} (h : ∀ i ≤ n, p i = q i) :
    parabolaImage n p = parabolaImage n q := by
  rw [parabolaImage, parabolaImage]
  congr 1
  exact funext fun i => h i (Nat.lt_succ_iff.1 i.2)

/-- After division by three times the area of the polygon the polytope lies in the convex hull of
the points `p i`. -/
theorem parabolaImage_subset_smul_convexHull (hn : 2 ≤ n) (p : ℕ → V) :
    parabolaImage n p ⊆ (3 * ((n + 1).choose 3 : ℝ)) •
      convexHull ℝ (range fun i : Fin (n + 1) => p i) := by
  have hc : (0 : ℝ) < 3 * ((n + 1).choose 3 : ℝ) := by
    have : 0 < (n + 1).choose 3 := Nat.choose_pos (by omega)
    positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [parabolaImage_eq_convexHull hn]
  refine convexHull_min ?_ ((convex_convexHull ℝ _).smul _)
  rintro _ ⟨t, ht, rfl⟩
  have ht : t.numNodes + 1 = m + 1 := ht
  have ht' : t.numNodes = m := by omega
  set g := gkzVector volume (treeSubdivision (parabolaPoints (m + 1)) t) with hg
  have h1 : ∑ i, g i * 1 = 3 * ((m + 1 + 1).choose 3 : ℝ) := by
    rw [← treeVector_one_zero ht, ← gkzPoint_treeSubdivision hm _ ht']
    rfl
  have h2 : ∑ i, g i • p i = treeVector p t 0 := gkzPoint_treeSubdivision hm p ht'
  refine (Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne' _ _).2 (mem_convexHull_range_iff.2
    ⟨fun i => (3 * ((m + 1 + 1).choose 3 : ℝ))⁻¹ * g i, fun i => ?_, ?_, ?_⟩)
  · exact mul_nonneg (inv_pos.2 hc).le (sum_nonneg fun _ _ => measureReal_nonneg)
  · simp only [mul_one] at h1
    rw [← mul_sum, h1, inv_mul_cancel₀ hc.ne']
  · simp_rw [mul_smul]
    rw [← smul_sum, h2]

end TopComb.Polytopes
