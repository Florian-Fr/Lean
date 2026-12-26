module

public import TopComb.WarpedProducts.FlatTori

/-!
# Chapter 3, Section 6: flat tori in the product of two spheres

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 3.6.2, p. 88.

The direct product of `X` and `Y` is `WithLp 2 (X × Y)`. The sphere `S²` with its angular metric is
`AngSphere (EuclideanSpace ℝ (Fin 3))`, and the circle `S¹` of length `2π` is `AngSphere ℂ`. The
statement on tori is for the product `S² × S²`. The shortest paths of direct products are described
in Lemma 3.6.4.
-/

@[expose] public section

open Set TauCeti TopComb.Discontinuity TopComb.LengthSpaces TopComb.MetricGluing
open TopComb.WarpedProducts

namespace MetricGeometry

/-- **Exercise 3.6.2, the torus** (p. 88): the torus `S¹ × S¹` is locally isometric to the Euclidean
plane, and any two of its points are joined by a shortest path. -/
theorem exercise_3_6_2_flat :
    IsLocallyIsometricTo (WithLp 2 (AngSphere ℂ × AngSphere ℂ)) (EuclideanSpace ℝ (Fin 2)) ∧
      IsGeodesicSpace (WithLp 2 (AngSphere ℂ × AngSphere ℂ)) :=
  ⟨isLocallyIsometricTo_circleProd, isGeodesicSpace_circleProd⟩

/-- **Exercise 3.6.2, tori in `S² × S²`** (p. 88): through every point of `S² × S²` there is an
isometrically embedded torus `S¹ × S¹`, the product of two great circles. -/
theorem exercise_3_6_2_tori (p : WithLp 2 (AngSphere (EuclideanSpace ℝ (Fin 3)) ×
      AngSphere (EuclideanSpace ℝ (Fin 3)))) :
    ∃ F : WithLp 2 (AngSphere ℂ × AngSphere ℂ) → WithLp 2 (AngSphere (EuclideanSpace ℝ (Fin 3)) ×
      AngSphere (EuclideanSpace ℝ (Fin 3))), Isometry F ∧ p ∈ range F := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact Nat.one_lt_cast.2 (by norm_num)
  obtain ⟨i, j, hp⟩ := exists_torusMap_eq h h p
  exact ⟨torusMap i j, isometry_torusMap i j, hp⟩

end MetricGeometry
