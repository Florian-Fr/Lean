module

public import TopComb.ConvexSurfaceArea.GaugeFormula
public import TopComb.ConvexSurfaceArea.MinimalSurfaceArea
public import TopComb.ConvexSurfaceArea.ReverseIsoperimetric

/-!
# Chapter 14: The reverse isoperimetric inequality

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2, p. 337. The text quotes K. Ball's
reverse isoperimetric inequality: among the affine images of volume one of a convex body there is
one whose surface area is at most that of the regular simplex of volume one, and for symmetric
convex bodies the cube takes the place of the simplex.

The surface area `TopComb.ConvexSurfaceArea.surfaceArea C` is the `(n - 1)`-dimensional Euclidean
Hausdorff measure of the boundary of `C`. A regular simplex is an equilateral one, and
`s.closedInterior` is the simplex with the vertices `s.points i` as a set of points.
-/

public section

open MeasureTheory Module Set TopComb TopComb.ConvexSurfaceArea

open scoped ENNReal Nat

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **The reverse isoperimetric inequality** (p. 337). Every compact convex set `C` in `ℝ^n` with
interior points has an affine image of volume one whose surface area is at most that of every
regular `n`-dimensional simplex of volume one. -/
theorem page_337_reverse_isoperimetric {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (hCc : IsCompact C) (hi : (interior C).Nonempty) :
    ∃ f : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n), volume (f '' C) = 1 ∧
      ∀ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n, s.Equilateral →
        volume s.closedInterior = 1 →
        surfaceArea (f '' C) ≤ surfaceArea s.closedInterior := by
  obtain ⟨f, h1, h2⟩ := exists_affineEquiv_surfaceArea_le hC hCc hi
  refine ⟨f, h1, fun s hs hv ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [surfaceArea]
  · rw [finrank_euclideanSpace_fin] at h2
    rwa [surfaceArea_closedInterior_of_equilateral hn finrank_euclideanSpace_fin s hs hv]

/-- **The reverse isoperimetric inequality for symmetric convex bodies** (p. 337). Every compact
convex set `C = -C` in `ℝ^n` with interior points has a linear image of volume one whose surface
area is at most that of the unit cube `[0, 1]^n`. -/
theorem page_337_reverse_isoperimetric_symmetric {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricBody C) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), volume (A '' C) = 1 ∧
      surfaceArea (A '' C) ≤
        surfaceArea {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  obtain ⟨A, h1, h2⟩ := exists_linearEquiv_surfaceArea_le hC
  refine ⟨A, h1, ?_⟩
  rw [finrank_euclideanSpace_fin] at h2
  rwa [surfaceArea_unitCube, Fintype.card_fin]

/-- The unit cube `[0, 1]^n` has volume one and surface area `2n` (p. 337). -/
theorem page_337_cube :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} = 1 ∧
      surfaceArea {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} = 2 * n :=
  ⟨volume_unitCube _, by rw [surfaceArea_unitCube, Fintype.card_fin]⟩

/-- For `n ≥ 1` there is a regular simplex of volume one in `ℝ^n`, and every such simplex has the
surface area `n^(3/2) (n + 1)^((n + 1) / (2n)) / (n!)^(1/n)` (p. 337). -/
theorem page_337_simplex (hn : 1 ≤ n) :
    (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      s.Equilateral ∧ volume s.closedInterior = 1) ∧
    ∀ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n, s.Equilateral →
      volume s.closedInterior = 1 →
      surfaceArea s.closedInterior = ENNReal.ofReal
        ((n : ℝ) ^ (3 / 2 : ℝ) * (n + 1 : ℝ) ^ ((n + 1) / (2 * n) : ℝ) /
          (n ! : ℝ) ^ (1 / n : ℝ)) :=
  ⟨exists_equilateral_simplex_volume_eq_one (by lia) finrank_euclideanSpace_fin, fun s hs hv ↦
    surfaceArea_closedInterior_of_equilateral (by lia) finrank_euclideanSpace_fin s hs hv⟩

/-- **The regular simplex and the cube are extremal** (p. 337). No affine image of volume one of a
regular simplex of volume one, `n ≥ 1`, has a smaller surface area than the simplex, and no affine
image of volume one of the unit cube has a smaller surface area than the cube. Hence the bounds in
`page_337_reverse_isoperimetric` and `page_337_reverse_isoperimetric_symmetric` are best
possible. -/
theorem page_337_extremal (f : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (1 ≤ n → ∀ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n, s.Equilateral →
      volume s.closedInterior = 1 → volume (f '' s.closedInterior) = 1 →
      surfaceArea s.closedInterior ≤ surfaceArea (f '' s.closedInterior)) ∧
    (volume (f '' {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1}) = 1 →
      surfaceArea {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ≤
        surfaceArea (f '' {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1})) :=
  ⟨fun hn s hs hv hf ↦ surfaceArea_closedInterior_le_image_of_equilateral (by lia)
    finrank_euclideanSpace_fin s hs f (hf.trans hv.symm), fun hf ↦
    (surfaceArea_unitCube _).trans_le (surfaceArea_unitCube_le_image _ f hf)⟩

end LecturesOnDiscreteGeometry
