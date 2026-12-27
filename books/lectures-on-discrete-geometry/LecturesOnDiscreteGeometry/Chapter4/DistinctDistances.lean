module

public import TopComb.Incidences.DistinctDistances

/-!
# Chapter 4: Distinct distances

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.4, pp. 59–61.

The number `g(n)` is `minDistances n`, the least number of different distances between two of `n`
points in the plane. The constant in the bound is explicit.
-/

public section

open Finset TopComb.Incidences

namespace LecturesOnDiscreteGeometry

/-- **Proposition 4.4.1** (p. 59). The least number `g(n)` of different distances between two of `n`
points in the plane is at least `n^(4/5) / 256` for `n ≥ 2`. -/
theorem proposition_4_4_1 {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (4 / 5 : ℝ) / 256 ≤ minDistances n :=
  rpow_le_minDistances hn

/-- **Proposition 4.4.1 for a point set** (p. 59). Any `n ≥ 2` points in the plane have at least
`n^(4/5) / 256` different distances. -/
theorem proposition_4_4_1_point_set (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : 2 ≤ #P) :
    (#P : ℝ) ^ (4 / 5 : ℝ) / 256 ≤ {d : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ d = dist x y}.ncard := by
  convert rpow_le_card_distances hP using 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext d
  simp [distances, eq_comm, and_assoc]

end LecturesOnDiscreteGeometry
