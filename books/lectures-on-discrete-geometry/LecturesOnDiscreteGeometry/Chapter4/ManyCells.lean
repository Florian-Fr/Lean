module

public import TopComb.Arrangement.ManyCells.CuttingBound
public import TopComb.Arrangement.ManyCells.IncidenceComparison
public import TopComb.Arrangement.ManyCells.LineSets

/-!
# Chapter 4: The complexity of many cells in arrangements of lines

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.1, p. 43, and Exercise 4.3.3, p. 58.

`maxCellFaces 0 m n` is the number `K(m, n)` of p. 43, the largest total number of vertices of `m`
different cells in an arrangement of `n` lines in the plane. `maxCellFaces 1 m n` is the largest
total number of edges, which is considered in Exercise 4.3.3. For a finite set `L` of lines the
elements of `lineCells L` are the connected components of the complement of the lines;
`cellVertices L S` and `cellEdges L S` are the sets of the vertices and of the edges of a cell `S`.
`maxIncidences m n` is the largest number of incidences between `m` points and `n` lines.
-/

public section

open Module TopComb.AffineArrangement TopComb.Incidences

namespace LecturesOnDiscreteGeometry

/-- **The number `K(m, n)`** (p. 43). For `m ≤ C(n, 2) + n + 1`, the largest number of cells of an
arrangement of `n` lines, `maxCellFaces 0 m n` is the largest sum of the numbers of vertices of `m`
different cells in an arrangement of `n` lines in the plane. -/
theorem page_43_many_cells {m n : ℕ} (hm : m ≤ n.choose 2 + n + 1) : IsGreatest
    {N | ∃ (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
      (C : Finset (Set (EuclideanSpace ℝ (Fin 2)))), L.card = n ∧
        (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ (∀ S ∈ C, S ∈ lineCells L) ∧ C.card = m ∧
          ∑ S ∈ C, (cellVertices L S).ncard = N} (maxCellFaces 0 m n) :=
  isGreatest_vertices_eq hm

/-- **All cells** (p. 43). All cells of an arrangement of `n` lines together have at most
`4 C(n, 2)` vertices, and this number is attained: `K(m, n) = 4 C(n, 2)` for
`m ≥ C(n, 2) + n + 1`, where `K(m, n)` is the maximum for at most `m` cells. -/
theorem page_43_all_cells (m n : ℕ) : maxCellFaces 0 m n ≤ 4 * n.choose 2 ∧
    (n.choose 2 + n + 1 ≤ m → maxCellFaces 0 m n = 4 * n.choose 2) :=
  ⟨maxCellFaces_zero_le m n, maxCellFaces_zero_eq⟩

/-- **Incidences and cells** (p. 43). For `m, n ≥ 1`, the inequality `I(m, n) ≤ K(m, 2 n) / 2` holds
if and only if `n ≥ 2` and `m ≤ n (7 n - 3) / 2`. For all `m` and `n` the inequality
`I(m, n) ≤ K(m, 2 n) / 2 + m` holds. -/
theorem page_43_incidences (m n : ℕ) :
    (1 ≤ m → 1 ≤ n → (2 * maxIncidences m n ≤ maxCellFaces 0 m (2 * n) ↔
      2 ≤ n ∧ 2 * m + 3 * n ≤ 7 * n ^ 2)) ∧
      2 * maxIncidences m n ≤ maxCellFaces 0 m (2 * n) + 2 * m := by
  refine ⟨fun hm hn => two_mul_maxIncidences_le_iff.trans ?_, two_mul_maxIncidences_le_add m n⟩
  rw [or_iff_right (by omega), or_iff_right (by omega)]

/-- **The order of magnitude of `K(m, n)`** (p. 43). There is a constant `A` such that
`K(m, n) ≤ A (m^(2/3) n^(2/3) + m + n)` for all `m` and `n`, and
`m^(2/3) n^(2/3) + m + n ≤ A K(m, n)` for `n ≥ 2` and `1 ≤ m ≤ n^2`. -/
theorem page_43_order : ∃ A : ℝ, 0 < A ∧
    (∀ m n : ℕ, (maxCellFaces 0 m n : ℝ) ≤
      A * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n)) ∧
    ∀ m n : ℕ, 2 ≤ n → 1 ≤ m → m ≤ n ^ 2 →
      (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n ≤ A * maxCellFaces 0 m n := by
  obtain ⟨K, hK, h⟩ := exists_maxCellFaces_one_le
  refine ⟨K + 90, by positivity, fun m n => ?_, fun m n hn hm hmn => ?_⟩
  · refine ((Nat.cast_le.2 (maxCellFaces_zero_le_one m n)).trans (h m n)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (rpow_mul_rpow_add_le_maxCellFaces hn hm hmn).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- **Exercise 4.3.3** (p. 58), the edges of `m` cells. There is a constant `A` such that the sum of
the numbers of edges of `m` different cells in an arrangement of `n` lines in the plane is at most
`A (m^(2/3) n^(2/3) + m + n)`. -/
theorem exercise_4_3_3 : ∃ A : ℝ, 0 < A ∧
    ∀ (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
      (C : Finset (Set (EuclideanSpace ℝ (Fin 2)))),
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) → (∀ S ∈ C, S ∈ lineCells L) →
        (∑ S ∈ C, (cellEdges L S).ncard : ℝ) ≤
          A * ((C.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) + C.card + L.card) := by
  obtain ⟨K, hK, h⟩ := exists_maxCellFaces_one_le
  refine ⟨K, hK, fun L C hL hC => le_trans ?_ (h C.card L.card)⟩
  exact_mod_cast (isGreatest_edges C.card L.card).2 ⟨L, C, rfl, hL, hC, le_rfl, rfl⟩

end LecturesOnDiscreteGeometry
