module

public import TopComb.Polytopes.TriangulationVectors

/-!
# Lecture 9: the associahedron in coordinates

G. M. Ziegler, *Lectures on Polytopes*, Example 9.11, pp. 306–310, and Exercise 9.7, p. 323.

The polygon `C_2(n + 1)` has the vertices `v_i = (i, i ^ 2)` for `0 ≤ i ≤ n`, with `n ≥ 2`; in Lean
they are `parabolaPoints n i`. The simplex has the vertices `e_0 = 0, e_1, …, e_n` in `ℝ ^ n`; in
Lean they are `unitPoint n i`. The coordinate `x_(k + 1)` of a point is `x k` for `k : Fin n`.

The polytope `Σ(C_2(n + 1))` is `parabolaAssociahedron n`, and `triangulationVector (unitPoint n) T`
is the point `v ^ T`: the sum of the vectors `(j - i) (k - i) (k - j) / 2 • (e_i + e_j + e_k)` over
the triangles `i < j < k` of the triangulation `T`. The minimum of the functional of the diagonal
`(i, j)` is `diagonalMinimum (j - i)`, where `diagonalMinimum d = C(d + 1, 3) (3 d ^ 2 - 2) / 10`.
-/

public section

open MeasureTheory Convex TopComb TopComb.Polytopes TopComb.Subdivisions TopComb.FiberPolytopes
open Set (range)
open scoped Pointwise

namespace LecturesOnPolytopes

variable {n : ℕ}

/-- **Example 9.11, the secondary polytope** (p. 306). There is a linear map `π` with `π e_i = v_i`
for `0 ≤ i ≤ n`, and `Σ(C_2(n + 1))` is `3 vol C_2(n + 1)` times the fiber polytope of the
projection `π` from the simplex to the polygon. -/
theorem example_9_11_secondary (hn : 2 ≤ n) : ∃ π : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
    (∀ i ≤ n, π (unitPoint n i) = !₂[(i : ℝ), (i : ℝ) ^ 2]) ∧
      parabolaAssociahedron n = (3 * volume.real (convexHull ℝ (range (parabolaPoints n)))) •
        fiberPolytope volume (convexHull ℝ (range fun i : Fin (n + 1) => unitPoint n i)) π := by
  have h : ∀ i ≤ n, Fintype.linearCombination ℝ (fun k : Fin n => parabola ((k : ℕ) + 1 : ℕ))
      (unitPoint n i) = parabola i := by
    intro i hi
    have hx := unitFunctional_unitPoint (H := fun i => (i : ℝ)) (by simp) hi
    have hy := unitFunctional_unitPoint (H := fun i => (i : ℝ) ^ 2) (by simp) hi
    rw [unitFunctional_apply] at hx hy
    ext l
    fin_cases l
    · simpa [Fintype.linearCombination_apply, mul_comm] using hx
    · simpa [Fintype.linearCombination_apply, mul_comm] using hy
  refine ⟨_, h, ?_⟩
  rw [volume_real_convexHull_parabolaPoints hn]
  exact parabolaImage_eq_smul_fiberPolytope hn _ h

/-- **Example 9.11, areas** (p. 306). The triangle with the vertices `v_i`, `v_j`, `v_k`, where
`i < j < k`, has the area `(j - i) (k - i) (k - j) / 2`, and this number is an integer. -/
theorem example_9_11_area {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    volume.real (convexHull ℝ {!₂[(i : ℝ), (i : ℝ) ^ 2], !₂[(j : ℝ), (j : ℝ) ^ 2],
      !₂[(k : ℝ), (k : ℝ) ^ 2]}) = ((j : ℝ) - i) * (k - i) * (k - j) / 2 ∧
      ∃ z : ℤ, ((j : ℝ) - i) * (k - i) * (k - j) / 2 = z :=
  ⟨volume_real_triangle_parabola hij hjk, exists_parabolaArea_eq (i, j, k)⟩

/-- **Example 9.11, the vertices** (p. 306). The points `v ^ T` for the triangulations `T` of the
polygon without additional vertices are the vertices of `Σ(C_2(n + 1))`, and different
triangulations give different points. -/
theorem example_9_11_coordinates (hn : 2 ≤ n) :
    Set.BijOn (triangulationVector (unitPoint n))
      {T : Subdivision (parabolaPoints n) | T.IsTriangulation}
      ((parabolaAssociahedron n).extremePoints ℝ) :=
  bijOn_triangulationVector_extremePoints hn (affineIndependent_unitPoint n)

/-- **Example 9.11, the area of the polygon** (p. 307, Exercise 9.7, p. 323). -/
theorem example_9_11_volume (hn : 2 ≤ n) :
    volume.real (convexHull ℝ (range fun i : Fin (n + 1) =>
      (!₂[(i : ℝ), (i : ℝ) ^ 2] : EuclideanSpace ℝ (Fin 2)))) = (n + 1).choose 3 :=
  volume_real_convexHull_parabolaPoints hn

/-- **Example 9.11, the barycenter of the polygon** (p. 307, Exercise 9.7, p. 323). -/
theorem example_9_11_barycenter (hn : 2 ≤ n) :
    ⨍ x in convexHull ℝ (range fun i : Fin (n + 1) =>
      (!₂[(i : ℝ), (i : ℝ) ^ 2] : EuclideanSpace ℝ (Fin 2))), x =
        !₂[(n : ℝ) / 2, (6 * (n : ℝ) ^ 2 + 1) / 15] :=
  setAverage_convexHull_parabolaPoints hn

/-- **Example 9.11, the equations** (p. 308). The affine hull of `Σ(C_2(n + 1))` is the set of the
solutions of two linear equations, whose right sides are `3 vol(C_2(n + 1))` times the coordinates
of the barycenter. -/
theorem example_9_11_equations (hn : 2 ≤ n) :
    (affineSpan ℝ (parabolaAssociahedron n) : Set (Fin n → ℝ)) =
      {x | ∑ k : Fin n, ((k : ℝ) + 1) * x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
        ∑ k : Fin n, ((k : ℝ) + 1) ^ 2 * x k = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30} ∧
    3 * ((n + 1).choose 3 : ℝ) * (n / 2) = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      3 * ((n + 1).choose 3 : ℝ) * ((6 * (n : ℝ) ^ 2 + 1) / 15) =
        (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 := by
  refine ⟨Set.ext fun x => mem_affineSpan_parabolaAssociahedron_iff hn, ?_, ?_⟩ <;>
    rw [cast_choose_three] <;> ring

/-- **Example 9.11, the functionals** (p. 308). Let `f(x, y) = max {0, -y + (i + j) x - i j}` for a
diagonal `(i, j)`. The value at the vertex `v_k` is `max {0, (k - i) (j - k)}`, and the functional
with these coefficients is a sum over the indices between `i` and `j`. -/
theorem example_9_11_functional {i j : ℕ} (hij : i ≤ j) :
    (∀ k : ℕ, max 0 (-(k : ℝ) ^ 2 + ((i : ℝ) + j) * k - i * j) = diagonalForm i j k) ∧
      (∀ k : ℕ, diagonalForm i j k = max 0 (((k : ℝ) - i) * (j - k))) ∧
        ∀ x : Fin n → ℝ, ∑ k : Fin n, diagonalForm i j (k + 1) * x k =
          ∑ k ∈ {k : Fin n | i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j},
            ((k : ℝ) + 1 - i) * (j - (k + 1)) * x k := by
  refine ⟨fun k => ?_, fun k => rfl, fun x => ?_⟩
  · rw [diagonalForm]
    congr 1
    ring
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [diagonalForm_of_le h.1 h.2]
      push_cast
      ring
    · rw [diagonalForm_of_outside hij (by omega), zero_mul]

/-- **Example 9.11, the minimum of the functional of a diagonal** (pp. 308–309). For the diagonal
`(i, j)` the value at `v ^ T` is at least `C(j - i + 1, 3) (3 (j - i) ^ 2 - 2) / 10`, with equality
if and only if the triangulation `T` contains the diagonal. Such triangulations exist. -/
theorem example_9_11_minimum (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : (i : ℕ) + 2 ≤ j) :
    (∀ T : Subdivision (parabolaPoints n), T.IsTriangulation →
      diagonalMinimum (j - i) ≤
          ∑ k : Fin n, diagonalForm i j (k + 1) * triangulationVector (unitPoint n) T k ∧
        (∑ k : Fin n, diagonalForm i j (k + 1) * triangulationVector (unitPoint n) T k =
          diagonalMinimum (j - i) ↔ {i, j} ∈ T.cells)) ∧
    (∃ T : Subdivision (parabolaPoints n), T.IsTriangulation ∧ {i, j} ∈ T.cells) ∧
      diagonalMinimum (j - i) =
        ((j - i + 1 : ℕ).choose 3) * (3 * ((j - i : ℕ) : ℝ) ^ 2 - 2) / 10 := by
  refine ⟨fun T hT => ?_, ?_, rfl⟩
  · obtain ⟨t, ht, h1, h2⟩ := exists_tree_of_isTriangulation hn (unitPoint n) hT
    rw [h1, h2 i j hij]
    exact sum_diagonalForm_mul_treeVector_eq_iff hij (Nat.lt_succ_iff.1 j.2) ht
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, ht, h⟩ := exists_mem_chords hij (Nat.lt_succ_iff.1 j.2)
    have ha := isConvexPolygon_parabolaPoints m
    exact ⟨treeSubdivision (parabolaPoints (m + 1)) t,
      isTriangulation_treeSubdivision ha (by omega) (by omega),
      (pair_mem_treeSubdivision_iff ha (by omega) (by omega) (Fin.lt_def.2 (by omega))).2 (.inr h)⟩

/-- **Example 9.11, the linear description** (p. 309). The polytope `Σ(C_2(n + 1))` is given by two
equations and by one inequality for each diagonal `(i, j)`. -/
theorem example_9_11_inequalities (hn : 2 ≤ n) :
    parabolaAssociahedron n = {x : Fin n → ℝ |
      ∑ k : Fin n, ((k : ℝ) + 1) * x k = ((n : ℝ) ^ 4 - n ^ 2) / 4 ∧
      ∑ k : Fin n, ((k : ℝ) + 1) ^ 2 * x k = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 ∧
      ∀ i j : ℕ, i < j → j ≤ n → 1 < j - i → j - i < n →
        ((j - i + 1 : ℕ).choose 3) * (3 * ((j - i : ℕ) : ℝ) ^ 2 - 2) / 10 ≤
          ∑ k : Fin n, max 0 (((k : ℝ) + 1 - i) * (j - (k + 1))) * x k} := by
  ext x
  refine (mem_parabolaAssociahedron_iff hn).trans (and_congr_right fun _ =>
    and_congr_right fun _ => ?_)
  simp only [diagonalForm, diagonalMinimum, Nat.cast_add, Nat.cast_one]
  exact ⟨fun h i j _ h2 h3 => h i j (by omega) h2,
    fun h i j h1 h2 => h i j (by omega) h2 (by omega)⟩

/-- **Example 9.11, the facets** (pp. 308–309). The facets of `Σ(C_2(n + 1))` are the sets of the
points with equality in the inequality of one diagonal. -/
theorem example_9_11_facets (hn : 2 ≤ n) {F : Set (Fin n → ℝ)} :
    IsFacet (parabolaAssociahedron n) F ↔
      ∃ i j : ℕ, i < j ∧ j ≤ n ∧ 1 < j - i ∧ j - i < n ∧ F = {x ∈ parabolaAssociahedron n |
        ∑ k : Fin n, max 0 (((k : ℝ) + 1 - i) * (j - (k + 1))) * x k =
          ((j - i + 1 : ℕ).choose 3) * (3 * ((j - i : ℕ) : ℝ) ^ 2 - 2) / 10} := by
  rw [isFacet_parabolaAssociahedron_iff hn]
  simp only [diagonalForm, diagonalMinimum, Nat.cast_add, Nat.cast_one]
  refine exists₂_congr fun i j => ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, h2, by omega, ?_, h4⟩
    by_contra h
    exact h3 (Prod.ext (by simp only; omega) (by simp only; omega))
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by omega, h2, fun h => by simp only [Prod.mk.injEq] at h; omega, h5⟩

/-- **Example 9.11, the associahedron** (p. 309). The polytope `Σ(C_2(n + 1))` with `n = m + 1` has
the poset of nonempty faces of the associahedron of Example 0.10, and its dimension is `n - 2`. -/
theorem example_9_11_associahedron {m : ℕ} (hm : 1 ≤ m) :
    Nonempty ({F : Set (Fin (m + 1) → ℝ) // F ∈ PaperLib.polytopeFaces
        (parabolaAssociahedron (m + 1))} ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (associahedron m)}) ∧
    affineDim (parabolaAssociahedron (m + 1)) = m - 1 := by
  refine ⟨nonempty_orderIso_associahedron hm (affineIndependent_unitPoint (m + 1)), ?_⟩
  have := affineDim_parabolaImage (n := m + 1) (by omega) (affineIndependent_unitPoint (m + 1))
  rw [parabolaAssociahedron]
  omega

/-! ### The case `n = 4` -/

section Pentagon

open BinaryTree

private theorem trees_three {t : BinaryTree Unit} (h : t.numNodes + 1 = 4) :
    t = node () nil (node () nil (node () nil nil)) ∨
      t = node () nil (node () (node () nil nil) nil) ∨
      t = node () (node () nil nil) (node () nil nil) ∨
        t = node () (node () nil (node () nil nil)) nil ∨
          t = node () (node () (node () nil nil) nil) nil := by
  have h0 {s : BinaryTree Unit} (hs : s.numNodes = 0) : s = nil := by
    cases s with
    | nil => rfl
    | node _ l r => simp [numNodes] at hs
  have h1 {s : BinaryTree Unit} (hs : s.numNodes = 1) : s = node () nil nil := by
    cases s with
    | nil => simp [numNodes] at hs
    | node _ l r =>
      rw [numNodes] at hs
      rw [h0 (s := l) (by omega), h0 (s := r) (by omega)]
  have h2 {s : BinaryTree Unit} (hs : s.numNodes = 2) :
      s = node () nil (node () nil nil) ∨ s = node () (node () nil nil) nil := by
    cases s with
    | nil => simp [numNodes] at hs
    | node _ l r =>
      rw [numNodes] at hs
      rcases Nat.eq_zero_or_pos l.numNodes with hl | hl
      · exact .inl (by rw [h0 hl, h1 (s := r) (by omega)])
      · exact .inr (by rw [h1 (s := l) (by omega), h0 (s := r) (by omega)])
  cases t with
  | nil => simp [numNodes] at h
  | node _ l r =>
    rw [numNodes] at h
    have : l.numNodes = 0 ∨ l.numNodes = 1 ∨ l.numNodes = 2 := by omega
    rcases this with hl | hl | hl
    · rcases h2 (s := r) (by omega) with hr | hr <;> rw [h0 hl, hr] <;> simp
    · rw [h1 hl, h1 (s := r) (by omega)]; simp
    · rcases h2 hl with hl' | hl' <;> rw [h0 (s := r) (by omega), hl'] <;> simp

private theorem treeVector_five :
    treeVector (unitPoint 4) (node () nil (node () nil (node () nil nil))) 0 = ![9, 4, 1, 10] ∧
    treeVector (unitPoint 4) (node () nil (node () (node () nil nil) nil)) 0 = ![10, 1, 4, 9] ∧
    treeVector (unitPoint 4) (node () (node () nil nil) (node () nil nil)) 0 = ![1, 10, 1, 9] ∧
    treeVector (unitPoint 4) (node () (node () nil (node () nil nil)) nil) 0 = ![4, 1, 10, 6] ∧
    treeVector (unitPoint 4) (node () (node () (node () nil nil) nil) nil) 0 = ![1, 4, 9, 6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [treeVector_node, numNodes, parabolaArea, unitPoint] <;> norm_num

/-- **Example 9.11, a point for `n = 4`** (pp. 306–307). The triangulation with the triangles
`{0, 1, 4}`, `{1, 2, 3}`, `{1, 3, 4}`, which belongs to the bracketing `1((2.3)4)`, gives the point
`(10, 1, 4, 9)`. -/
theorem page_307_point : ∃ T : Subdivision (parabolaPoints 4), T.IsTriangulation ∧
    (∀ i j k : Fin 5, i < j → j < k → ({i, j, k} ∈ T.cells ↔
      (i, j, k) = (0, 1, 4) ∨ (i, j, k) = (1, 2, 3) ∨ (i, j, k) = (1, 3, 4))) ∧
    triangulationVector (unitPoint 4) T = ![10, 1, 4, 9] := by
  have ha := isConvexPolygon_parabolaPoints 3
  set t : BinaryTree Unit := node () nil (node () (node () nil nil) nil) with ht
  have h3 : t.numNodes = 3 := rfl
  have htri : triangles t 0 = {(0, 1, 4), (1, 2, 3), (1, 3, 4)} := by
    simp only [ht, triangles, numNodes]
    decide
  refine ⟨treeSubdivision (parabolaPoints 4) t, isTriangulation_treeSubdivision ha (by norm_num) h3,
    fun i j k hij hjk => ?_, ?_⟩
  · refine (mem_treeSubdivision_iff ha (by norm_num) h3 hij hjk).trans ?_
    rw [htri]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    rfl
  · exact (triangulationVector_treeSubdivision (by norm_num) _ h3).trans treeVector_five.2.1

/-- **Example 9.11, the vertices for `n = 4`** (p. 310). The polytope `Σ(C_2(5))` is a polygon with
five vertices. -/
theorem page_310_pentagon : affineDim (parabolaAssociahedron 4) = 2 ∧
    (parabolaAssociahedron 4).extremePoints ℝ =
      {![1, 4, 9, 6], ![4, 1, 10, 6], ![9, 4, 1, 10], ![10, 1, 4, 9], ![1, 10, 1, 9]} := by
  refine ⟨(example_9_11_associahedron (m := 3) (by norm_num)).2, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := treeVector_five
  rw [parabolaAssociahedron, ← (bijOn_treeVector_extremePoints (n := 4) (by norm_num)
    (affineIndependent_unitPoint 4)).image_eq]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases trees_three ht with rfl | rfl | rfl | rfl | rfl <;>
      simp only [h1, h2, h3, h4, h5] <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨_, rfl, h5⟩, ⟨_, rfl, h4⟩, ⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩, ⟨_, rfl, h3⟩]

end Pentagon

/-- **Example 9.11, the linear system for `n = 4`** (p. 309). -/
theorem page_309_system : parabolaAssociahedron 4 = {x : Fin 4 → ℝ |
    x 0 + 2 * x 1 + 3 * x 2 + 4 * x 3 = 60 ∧ x 0 + 4 * x 1 + 9 * x 2 + 16 * x 3 = 194 ∧
      1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 10 ≤ 2 * x 0 + 2 * x 1 ∧ 10 ≤ 2 * x 1 + 2 * x 2} := by
  have h2 : diagonalMinimum 2 = 1 := diagonalMinimum_two
  have h3 : diagonalMinimum 3 = 10 := by norm_num [diagonalMinimum, Nat.choose]
  ext x
  have e02 : ∑ k : Fin 4, diagonalForm 0 2 (k + 1) * x k = x 0 := by
    simp [Fin.sum_univ_four, diagonalForm]; norm_num
  have e13 : ∑ k : Fin 4, diagonalForm 1 3 (k + 1) * x k = x 1 := by
    simp [Fin.sum_univ_four, diagonalForm]; norm_num
  have e24 : ∑ k : Fin 4, diagonalForm 2 4 (k + 1) * x k = x 2 := by
    simp [Fin.sum_univ_four, diagonalForm]; norm_num
  have e03 : ∑ k : Fin 4, diagonalForm 0 3 (k + 1) * x k = 2 * x 0 + 2 * x 1 := by
    simp [Fin.sum_univ_four, diagonalForm]; norm_num
  have e14 : ∑ k : Fin 4, diagonalForm 1 4 (k + 1) * x k = 2 * x 1 + 2 * x 2 := by
    simp [Fin.sum_univ_four, diagonalForm]; norm_num
  have m1 : ∑ k : Fin 4, ((k : ℝ) + 1) * x k = x 0 + 2 * x 1 + 3 * x 2 + 4 * x 3 := by
    simp [Fin.sum_univ_four]; norm_num
  have m2 : ∑ k : Fin 4, ((k : ℝ) + 1) ^ 2 * x k = x 0 + 4 * x 1 + 9 * x 2 + 16 * x 3 := by
    simp [Fin.sum_univ_four]; norm_num
  rw [mem_parabolaAssociahedron_iff (by norm_num), m1, m2]
  norm_num
  refine fun _ _ => ⟨fun h => ?_, fun ⟨h02, h13, h24, h03, h14⟩ i j hij hj hlt => ?_⟩
  · have h02 := h 0 2 (by norm_num) (by norm_num) (by norm_num)
    have h13 := h 1 3 (by norm_num) (by norm_num) (by norm_num)
    have h24 := h 2 4 (by norm_num) (by norm_num) (by norm_num)
    have h03 := h 0 3 (by norm_num) (by norm_num) (by norm_num)
    have h14 := h 1 4 (by norm_num) (by norm_num) (by norm_num)
    rw [e02, h2] at h02
    rw [e13, h2] at h13
    rw [e24, h2] at h24
    rw [e03, h3] at h03
    rw [e14, h3] at h14
    exact ⟨h02, h13, h24, h03, h14⟩
  · have hc : (i, j) = (0, 2) ∨ (i, j) = (1, 3) ∨ (i, j) = (2, 4) ∨ (i, j) = (0, 3) ∨
        (i, j) = (1, 4) := by
      simp only [Prod.mk.injEq]
      omega
    simp only [Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e02, h2]; exact h02
    · rw [e13, h2]; exact h13
    · rw [e24, h2]; exact h24
    · rw [e03, h3]; exact h03
    · rw [e14, h3]; exact h14

end LecturesOnPolytopes
