module

public import TopComb.KSets.HalvingTriangles

/-!
# Chapter 11: Halving triangles in space

J. Matoušek, *Lectures on Discrete Geometry*, pp. 270 and 286–288.

The points are given as a family `p` with values in `ℝ³ = EuclideanSpace ℝ (Fin 3)`. General
position, `InGeneralPosition p`, means that any at most four of the points are affinely independent.
The set `halvingFacets p` consists of the sets `T` of three indices such that the plane through the
points of `T` has the same number of points on both sides. The numbers `HFAC_3(n)` and
`KFAC_3(n, k)` are `maxHalvingFacets 3 n` and `maxKFacets 3 n k`. -/

public section

open TopComb.KSets EuclideanSpace

namespace LecturesOnDiscreteGeometry

/-- **The number of halving triangles** (pp. 270 and 286–288), Sharir, Smorodinsky and Tardos. Any
`n` points in general position in space have at most `60 n^(5/2)` halving triangles, so
`HFAC_3(n) = O(n^(5/2))`. By Theorem 11.1.1 it is `KFAC_3(n, k) ≤ C n (k + 1)^(3/2)` for a constant
`C`. -/
theorem page_286_halving_triangles :
    (∀ {ι : Type*} [Finite ι] {p : ι → EuclideanSpace ℝ (Fin 3)}, InGeneralPosition p →
      ((halvingFacets p).ncard : ℝ) ≤ 60 * (Nat.card ι : ℝ) ^ (5 / 2 : ℝ)) ∧
    (∀ n : ℕ, (maxHalvingFacets 3 n : ℝ) ≤ 60 * (n : ℝ) ^ (5 / 2 : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, (maxKFacets 3 n k : ℝ) ≤ C * n * ((k : ℝ) + 1) ^ (3 / 2 : ℝ) :=
  ⟨fun hp => ncard_halvingFacets_space_le hp, maxHalvingFacets_three_le, 60 * sensitiveConstant 3,
    mul_pos (by norm_num) (sensitiveConstant_pos 3), maxKFacets_three_le⟩

end LecturesOnDiscreteGeometry
