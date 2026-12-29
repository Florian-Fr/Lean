module

public import TopComb.Incidences.GridDistances

/-!
# Chapter 4: Distances in the square grid

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.1, pp. 42 and 45.

The number `g(n)` is `minDistances n`, the least number of different distances between two of `n`
points in the plane. The square grid shows that `g(n) = O(n / √(log n))`. The logarithm is the
natural one, and the constant in the upper bound is explicit.
-/

public section

open Finset TopComb.Incidences

namespace LecturesOnDiscreteGeometry

/-- **Upper bound for the number of distinct distances** (p. 42): for `n ≥ 2` the least number
`g(n)` of different distances between two of `n` points in the plane is at most
`124 n / √(log n)`. -/
theorem page_42_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    (minDistances n : ℝ) ≤ 124 * (n / √(Real.log n)) :=
  minDistances_le_div_sqrt_log hn

/-- **The square grid** (p. 45). There is a constant `c > 0` such that for `s ≥ 2` and `n = s²` the
`n` points with coordinates in `{0, 1, …, s - 1}` have at least `c n / √(log n)` and at most
`124 n / √(log n)` different distances. -/
theorem page_45_square_grid : ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
    ∀ P : Set (EuclideanSpace ℝ (Fin 2)),
      P = {p | ∃ a b : ℕ, a < s ∧ b < s ∧ p = !₂[(a : ℝ), (b : ℝ)]} → P.ncard = s ^ 2 ∧
        c * ((s : ℝ) ^ 2 / √(Real.log ((s : ℝ) ^ 2))) ≤
          {d : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ d = dist x y}.ncard ∧
        ({d : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ d = dist x y}.ncard : ℝ) ≤
          124 * ((s : ℝ) ^ 2 / √(Real.log ((s : ℝ) ^ 2))) := by
  obtain ⟨c, hc, h⟩ := exists_le_card_distances_squareGrid
  refine ⟨c, hc, fun s hs P hP => ?_⟩
  have h1 : P = squareGrid s := by
    ext p
    simp [hP, mem_squareGrid, eq_comm]
  have h2 : {d : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ d = dist x y}.ncard =
      #(distances (squareGrid s)) := by
    rw [h1, ← Set.ncard_coe_finset]
    congr 1
    ext d
    simp [distances, eq_comm, and_assoc]
  rw [h2]
  exact ⟨by rw [h1, Set.ncard_coe_finset, card_squareGrid], h s hs, card_distances_squareGrid_le hs⟩

end LecturesOnDiscreteGeometry
