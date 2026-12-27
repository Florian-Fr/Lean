module

public import TopComb.Polytopes.TriangulationVectors

/-!
# Lecture 9: the associahedron with vertices on a sphere

G. M. Ziegler, *Lectures on Polytopes*, Proposition 9.12, p. 311, and a remark on p. 316.

The simplex has the vertices `f_i = e_1 + ⋯ + e_i` in `ℝ ^ n` for `0 ≤ i ≤ n`; in Lean they are
`staircasePoint n i`. The polygon has the vertices `(i, i ^ 2)` for `0 ≤ i ≤ n`, with `n ≥ 2`. The
coordinate `x_(k + 1)` of a point is `x k` for `k : Fin n`. The scaled fiber polytope of the
proposition is `sphericalAssociahedron n`, and `triangulationVector (staircasePoint n) T` is the
point `v ^ T`: the sum of the vectors `(j - i) (k - i) (k - j) / 2 • (f_i + f_j + f_k)` over the
triangles `i < j < k` of the triangulation `T`.
-/

public section

open MeasureTheory Convex TopComb TopComb.Polytopes TopComb.Subdivisions TopComb.FiberPolytopes
open Set (range)
open scoped Pointwise

namespace LecturesOnPolytopes

variable {n : ℕ}

/-- **Proposition 9.12, the projection** (p. 311). There is a linear map `π` with
`π f_i = (i, i ^ 2)` for `0 ≤ i ≤ n`. It sends `e_i` to `(1, 2 i - 1)`, and the polytope is
`3 C(n + 1, 3)` times the fiber polytope of the projection `π` from the simplex to the polygon. -/
theorem proposition_9_12_projection (hn : 2 ≤ n) :
    ∃ π : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ i ≤ n, π (staircasePoint n i) = !₂[(i : ℝ), (i : ℝ) ^ 2]) ∧
      (∀ k : Fin n, π (Pi.single k 1) = !₂[1, 2 * ((k : ℝ) + 1) - 1]) ∧
      sphericalAssociahedron n = (3 * ((n + 1).choose 3 : ℝ)) •
        fiberPolytope volume (convexHull ℝ (range fun i : Fin (n + 1) => staircasePoint n i))
          π := by
  set π : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Fintype.linearCombination ℝ fun k : Fin n => !₂[(1 : ℝ), 2 * ((k : ℝ) + 1) - 1] with hπ
  have h : ∀ i ≤ n, π (staircasePoint n i) = parabola i := by
    intro i hi
    have hx := staircaseFunctional_staircasePoint (fun i => (i : ℝ)) hi
    have hy := staircaseFunctional_staircasePoint (fun i => (i : ℝ) ^ 2) hi
    rw [staircaseFunctional_apply] at hx hy
    ext l
    fin_cases l
    · simpa [hπ, Fintype.linearCombination_apply, mul_comm] using hx
    · have e (k : Fin n) : (((k + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) = 2 * ((k : ℝ) + 1) - 1 := by
        push_cast; ring
      simp_rw [e] at hy
      simpa [hπ, Fintype.linearCombination_apply, mul_comm] using hy
  refine ⟨π, h, fun k => ?_, parabolaImage_eq_smul_fiberPolytope hn π h⟩
  rw [hπ, Fintype.linearCombination_apply_single, one_smul]

/-- **Proposition 9.12 and Example 9.11** (p. 311). The polytope is the image of the polytope of
Example 9.11 under a linear map that sends `e_i` to `f_i` for `0 ≤ i ≤ n`. -/
theorem proposition_9_12_transformation (hn : 2 ≤ n) : ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
    (∀ i ≤ n, L (unitPoint n i) = staircasePoint n i) ∧
      L '' parabolaAssociahedron n = sphericalAssociahedron n := by
  set L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun l => unitFunctional n fun i => if (l : ℕ) < i then 1 else 0 with hL
  have h : ∀ i ≤ n, L (unitPoint n i) = staircasePoint n i := fun i hi => funext fun l =>
    unitFunctional_unitPoint (H := fun i => if (l : ℕ) < i then 1 else 0) (by simp) hi
  refine ⟨L, h, ?_⟩
  rw [parabolaAssociahedron, image_parabolaImage hn]
  exact parabolaImage_congr h

/-- **Proposition 9.12, the vertices** (p. 311). The points `v ^ T` for the triangulations `T` of
the polygon without additional vertices are the vertices of the polytope, and different
triangulations give different points. The coordinates of the points `v ^ T` are integers. -/
theorem proposition_9_12_vertices (hn : 2 ≤ n) :
    Set.BijOn (triangulationVector (staircasePoint n))
        {T : Subdivision (parabolaPoints n) | T.IsTriangulation}
        ((sphericalAssociahedron n).extremePoints ℝ) ∧
      ∀ T : Subdivision (parabolaPoints n), T.IsTriangulation →
        ∀ k, ∃ z : ℤ, triangulationVector (staircasePoint n) T k = z := by
  refine ⟨bijOn_triangulationVector_extremePoints hn (affineIndependent_staircasePoint n),
    fun T hT k => ?_⟩
  obtain ⟨t, -, h, -⟩ := exists_tree_of_isTriangulation hn (staircasePoint n) hT
  rw [h]
  exact exists_treeVector_eq_intCast t 0 k

/-- **Proposition 9.12, the sphere** (p. 311). All vertices have the same distance from the
origin. -/
theorem proposition_9_12_sphere (hn : 2 ≤ n) {v : Fin n → ℝ}
    (hv : v ∈ (sphericalAssociahedron n).extremePoints ℝ) :
    ∑ k, v k ^ 2 = (n + 1).choose 3 * (30 * (n : ℝ) ^ 4 - 33 * n ^ 2 + 2) / 70 :=
  sum_sq_eq_of_mem_extremePoints_sphericalAssociahedron hn hv

/-- **Proposition 9.12, the equations** (p. 311). The affine hull of the polytope is the set of the
solutions of two linear equations, and its dimension is `n - 2`. -/
theorem proposition_9_12_equations (hn : 2 ≤ n) :
    (affineSpan ℝ (sphericalAssociahedron n) : Set (Fin n → ℝ)) =
      {x | ∑ k, x k = (n : ℝ) ^ 2 * (n ^ 2 - 1) / 4 ∧
        ∑ k : Fin n, (2 * ((k : ℝ) + 1) - 1) * x k = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30} ∧
    affineDim (sphericalAssociahedron n) = n - 2 ∧
    3 * ((n + 1).choose 3 : ℝ) * (n / 2) = (n : ℝ) ^ 2 * (n ^ 2 - 1) / 4 ∧
      3 * ((n + 1).choose 3 : ℝ) * ((6 * (n : ℝ) ^ 2 + 1) / 15) =
        (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 := by
  refine ⟨Set.ext fun x => ?_, ?_, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_affineSpan_sphericalAssociahedron_iff hn, Set.mem_ofPred_eq,
      show (n : ℝ) ^ 2 * (n ^ 2 - 1) / 4 = ((n : ℝ) ^ 4 - n ^ 2) / 4 by ring]
    have (k : Fin n) : 2 * ((k : ℝ) + 1) - 1 = 2 * k + 1 := by ring
    simp_rw [this]
  · have := affineDim_parabolaImage hn (affineIndependent_staircasePoint n)
    rw [sphericalAssociahedron]
    omega
  · rw [cast_choose_three]; ring
  · rw [cast_choose_three]; ring

private theorem functional_eq (i j : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ {k : Fin n | i + 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j},
        ((-2 : ℝ) * ((k : ℝ) + 1) + 1 + i + j) * x k =
      ∑ k ∈ {k : Fin n | i ≤ (k : ℕ) ∧ (k : ℕ) < j}, ((i : ℝ) + j - 2 * k - 1) * x k := by
  simp only [Nat.succ_le_iff]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Proposition 9.12, the linear description** (p. 311). The polytope is given by two equations
and by one inequality for each diagonal `(i, j)`; the sum on the left side of the inequality is over
the coordinates with the numbers `i + 1, …, j`. -/
theorem proposition_9_12 (hn : 2 ≤ n) :
    sphericalAssociahedron n = {x : Fin n → ℝ |
      ∑ k, x k = (n : ℝ) ^ 2 * (n ^ 2 - 1) / 4 ∧
      ∑ k : Fin n, (2 * ((k : ℝ) + 1) - 1) * x k = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 ∧
      ∀ i j : ℕ, i < j → j ≤ n → 2 ≤ j - i → j - i ≤ n - 1 →
        ((j - i + 1 : ℕ).choose 3) * (3 * ((j - i : ℕ) : ℝ) ^ 2 - 2) / 10 ≤
          ∑ k ∈ {k : Fin n | i + 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j},
            ((-2 : ℝ) * ((k : ℝ) + 1) + 1 + i + j) * x k} := by
  ext x
  rw [mem_sphericalAssociahedron_iff hn, Set.mem_ofPred_eq,
    show (n : ℝ) ^ 2 * (n ^ 2 - 1) / 4 = ((n : ℝ) ^ 4 - n ^ 2) / 4 by ring]
  have (k : Fin n) : 2 * ((k : ℝ) + 1) - 1 = 2 * k + 1 := by ring
  simp_rw [this, functional_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i j _ h2 h3 h4 => ?_,
    fun h i j h1 h2 h3 => ?_⟩
  · exact h i j (by omega) h2 (by omega)
  · exact h i j (by omega) h2 (by omega) (by omega)

/-- **Proposition 9.12, the facets** (p. 311). The inequalities define facets: the facets of the
polytope are the sets of the points with equality in the inequality of one diagonal. -/
theorem proposition_9_12_facets (hn : 2 ≤ n) {F : Set (Fin n → ℝ)} :
    IsFacet (sphericalAssociahedron n) F ↔
      ∃ i j : ℕ, i < j ∧ j ≤ n ∧ 2 ≤ j - i ∧ j - i ≤ n - 1 ∧ F = {x ∈ sphericalAssociahedron n |
        ∑ k ∈ {k : Fin n | i + 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j},
          ((-2 : ℝ) * ((k : ℝ) + 1) + 1 + i + j) * x k =
            ((j - i + 1 : ℕ).choose 3) * (3 * ((j - i : ℕ) : ℝ) ^ 2 - 2) / 10} := by
  rw [isFacet_sphericalAssociahedron_iff hn]
  simp_rw [functional_eq]
  refine exists₂_congr fun i j => ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, h2, by omega, ?_, h4⟩
    by_contra h
    exact h3 (Prod.ext (by simp only; omega) (by simp only; omega))
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by omega, h2, fun h => by simp only [Prod.mk.injEq] at h; omega, h5⟩

/-- **Proposition 9.12, the minima** (pp. 308 and 311). The functional of the diagonal `(i, j)` is
minimal at exactly those points `v ^ T` whose triangulation contains the diagonal. -/
theorem proposition_9_12_minimum (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : (i : ℕ) + 2 ≤ j)
    {T : Subdivision (parabolaPoints n)} (hT : T.IsTriangulation) :
    ∑ k ∈ {k : Fin n | (i : ℕ) + 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j},
      ((-2 : ℝ) * ((k : ℝ) + 1) + 1 + (i : ℕ) + (j : ℕ)) *
        triangulationVector (staircasePoint n) T k =
          ((j - i + 1 : ℕ).choose 3) * (3 * ((j - i : ℕ) : ℝ) ^ 2 - 2) / 10 ↔ {i, j} ∈ T.cells := by
  obtain ⟨t, ht, h1, h2⟩ := exists_tree_of_isTriangulation hn (staircasePoint n) hT
  rw [functional_eq, h1, h2 i j hij]
  exact (sum_mul_treeVector_staircasePoint_eq_iff hij (Nat.lt_succ_iff.1 j.2) ht).2

/-- **The associahedron of Proposition 9.12** (p. 311). The polytope with `n = m + 1` has the poset
of nonempty faces of the associahedron of Example 0.10. -/
theorem proposition_9_12_associahedron {m : ℕ} (hm : 1 ≤ m) :
    Nonempty ({F : Set (Fin (m + 1) → ℝ) // F ∈ PaperLib.polytopeFaces
        (sphericalAssociahedron (m + 1))} ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (associahedron m)}) :=
  nonempty_orderIso_associahedron hm (affineIndependent_staircasePoint (m + 1))

/-- **The order of the coordinates** (p. 316). The coordinates of all points of the polytope of
Proposition 9.12, in particular those of the vertices, are strictly decreasing. Consecutive
coordinates differ by at least one, and all coordinates are at least one. -/
theorem page_316_decreasing (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ sphericalAssociahedron n) :
    StrictAnti x ∧ (∀ k l : Fin n, (l : ℕ) = k + 1 → x l + 1 ≤ x k) ∧ ∀ k, 1 ≤ x k := by
  have h (k l : Fin n) (hkl : (l : ℕ) = k + 1) := add_one_le_of_mem_sphericalAssociahedron hx hkl
  refine ⟨?_, h, one_le_of_mem_sphericalAssociahedron hn hx⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Fin.strictAnti_iff_succ_lt.2 fun k => by linarith [h k.castSucc k.succ (by simp)]

/-- **The associahedron in the simplex** (p. 316). After division by `3 C(n + 1, 3)` the polytope
lies in the simplex with the vertices `f_0, …, f_n`. -/
theorem page_316_simplex (hn : 2 ≤ n) :
    (3 * ((n + 1).choose 3 : ℝ))⁻¹ • sphericalAssociahedron n ⊆
      convexHull ℝ (range fun i : Fin (n + 1) => staircasePoint n i) := by
  have hc : (3 * ((n + 1).choose 3 : ℝ)) ≠ 0 := by
    have : 0 < (n + 1).choose 3 := Nat.choose_pos (by omega)
    positivity
  rw [Set.smul_set_subset_iff₀ (inv_ne_zero hc), inv_inv]
  exact parabolaImage_subset_smul_convexHull hn (staircasePoint n)

end LecturesOnPolytopes
