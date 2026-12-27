module

public import TauCeti.NumberTheory.GeometryOfNumbers.LinearForms
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Integer points close to a ray

`TopComb.exists_int_dist_ray_le`: if `ε R ≥ 1`, then for every ray from the origin in the plane
there is an integer point `z ≠ 0` with distance at most `ε` from a point `t u`, `0 ≤ t ≤ R`, of the
ray, and `|z|² ≤ R² + ε²`. This is Minkowski's theorem on linear forms for the coordinates with
respect to the direction `u` of the ray and the orthogonal direction; the integer point is replaced
by its negative if it lies on the other side.

Hence discs of radius `ε` around the nonzero integer points in a disc about the origin block the
view from the origin if the disc has radius at least `√(ε² + 1/ε²)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Example 2.1.2.
-/

public section

namespace TopComb

/-- **Integer points close to a ray.** Let `ε R ≥ 1`. For every unit vector `u` of the plane there
are an integer point `z ≠ 0` and `t ∈ [0, R]` such that `z` has distance at most `ε` from `t u`;
moreover `|z|² ≤ R² + ε²`. -/
theorem exists_int_dist_ray_le {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) (h : 1 ≤ ε * R)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ z : Fin 2 → ℤ, z ≠ 0 ∧
      ‖(!₂[(z 0 : ℝ), (z 1 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ R ^ 2 + ε ^ 2 ∧
      ∃ t, 0 ≤ t ∧ t ≤ R ∧ dist (t • u) !₂[(z 0 : ℝ), (z 1 : ℝ)] ≤ ε := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    simpa [Fin.sum_univ_two, hu] using this.symm
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, u 1; -u 1, u 0]
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two_of]
    linarith
  obtain ⟨z, hz, hle⟩ := Matrix.exists_ne_zero_int_abs_sum_mul_le A
    (by rw [hdet]; exact one_ne_zero)
    (a := ![R, ε]) (by intro i; fin_cases i <;> simpa) (by simpa [hdet, mul_comm] using h)
  have h0 : |u 0 * z 0 + u 1 * z 1| ≤ R := by simpa [A] using hle 0
  have h1 : |-u 1 * z 0 + u 0 * z 1| ≤ ε := by simpa [A] using hle 1
  -- the claim for an integer point on the right side of the origin
  have key : ∀ w : Fin 2 → ℤ, w ≠ 0 → 0 ≤ u 0 * w 0 + u 1 * w 1 → u 0 * w 0 + u 1 * w 1 ≤ R →
      |-u 1 * w 0 + u 0 * w 1| ≤ ε → ∃ z : Fin 2 → ℤ, z ≠ 0 ∧
        ‖(!₂[(z 0 : ℝ), (z 1 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ R ^ 2 + ε ^ 2 ∧
        ∃ t, 0 ≤ t ∧ t ≤ R ∧ dist (t • u) !₂[(z 0 : ℝ), (z 1 : ℝ)] ≤ ε := by
    intro w hw ht0 htR hs
    have hs2 : (-u 1 * w 0 + u 0 * w 1) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      gcongr
    refine ⟨w, hw, ?_, u 0 * w 0 + u 1 * w 1, ht0, htR, ?_⟩
    · rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      have : (w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 =
          (u 0 * w 0 + u 1 * w 1) ^ 2 + (-u 1 * w 0 + u 0 * w 1) ^ 2 := by
        linear_combination (-(w 0 : ℝ) ^ 2 - (w 1 : ℝ) ^ 2) * hu'
      rw [this]
      gcongr
    · rw [EuclideanSpace.dist_eq]
      refine Real.sqrt_le_iff.2 ⟨hε, le_trans (le_of_eq ?_) hs2⟩
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((u 0 * w 0 + u 1 * w 1) ^ 2 - (w 0 : ℝ) ^ 2 - (w 1 : ℝ) ^ 2) * hu'
  rcases le_total 0 (u 0 * z 0 + u 1 * z 1) with hs | hs
  · exact key z hz hs ((le_abs_self _).trans h0) h1
  · refine key (-z) (neg_ne_zero.2 hz) ?_ ?_ ?_
    · push_cast [Pi.neg_apply]
      linarith
    · push_cast [Pi.neg_apply]
      linarith [neg_abs_le (u 0 * z 0 + u 1 * z 1)]
    · push_cast [Pi.neg_apply]
      rw [← abs_neg]
      convert h1 using 2
      ring

end TopComb
