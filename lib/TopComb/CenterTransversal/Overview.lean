module

public import TopComb.CenterTransversal.CommonProjection
public import TopComb.CenterTransversal.Measures

/-!
# Center transversals

The entry module for `TopComb/CenterTransversal/`. The main result is the center transversal theorem
of R. T. Živaljević and S. T. Vrećica, *An extension of the ham sandwich theorem*, Bull. London
Math. Soc. 22 (1990), 183–186.

* **Center transversals** (`CenterTransversal.exists_affineSubspace`). For at most `r + 1` finite
  Borel measures on a real vector space of dimension `r + m` there is an affine subspace of
  dimension `r` such that every closed halfspace that contains it has at least the part `1/(m + 1)`
  of each measure. With `k = r + 1` measures in dimension `d` the part is `1/(d - k + 2)`.
* **Common center points of projections**
  (`CenterTransversal.exists_subspace_forall_le_measureReal`). At most `n - m + 1` probability
  measures on `ℝⁿ` have a common center point after the orthogonal projection to a suitable subspace
  of dimension `m`.
* **The ham sandwich theorem** for measures that may charge hyperplanes
  (`CenterTransversal.exists_hyperplane_half_le`).
* **Sections of the tautological bundle** (`CenterTransversal.exists_starProjection_eq_zero`,
  `CenterTransversal.exists_starProjection_eq`,
  `CenterTransversal.exists_starProjection_eq_of_convex`). At most `n - m` continuous vector fields
  on the Grassmannian of `m`-dimensional subspaces of `ℝⁿ` have values orthogonal to `V` at some
  `V`; the other two statements are the forms with one more vector field and with convex sets as
  values, which apply to further problems on transversals.

The example at the end is the case of two measures in space: there is a line such that every closed
halfspace that contains it has at least a third of each measure.
-/

public section

open MeasureTheory Module

namespace TopComb.CenterTransversal

example (μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 3))) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      (A : Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧
      finrank ℝ A.direction = 1 ∧ ∀ i, ∀ (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (a : ℝ),
        (∀ x ∈ A, a ≤ φ x) → 1 / 3 ≤ μ i {x | a ≤ φ x} := by
  obtain ⟨A, hne, hA, h⟩ := exists_affineSubspace (r := 1) (m := 2) (by simp) (by simp) μ
  refine ⟨A, hne, hA, fun i φ a ha => ?_⟩
  have h1 := h i φ a ha
  rwa [measure_univ, Nat.cast_ofNat, two_add_one_eq_three] at h1

end TopComb.CenterTransversal
