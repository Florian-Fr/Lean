module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities

/-!
# Decompositions of the identity into projections of rank one

Let `uᵢ` be unit vectors in a Euclidean space of dimension `n` and `wᵢ > 0` weights with
`∑ wᵢ ⟪uᵢ, x⟫ uᵢ = x` for all `x`, that is, `∑ wᵢ uᵢ ⊗ uᵢ = 1`. Such systems share several
properties with orthonormal bases, among them `∑ wᵢ ⟪uᵢ, x⟫² = ‖x‖²` and `∑ wᵢ = n`.

The main result is K. Ball's inequality for determinants: for `tᵢ > 0`,
`det (∑ wᵢ tᵢ uᵢ ⊗ uᵢ) ≥ ∏ tᵢ ^ wᵢ`. In an orthonormal basis `eⱼ` of eigenvectors the
eigenvalue at `eⱼ` is `∑ᵢ wᵢ ⟪uᵢ, eⱼ⟫² tᵢ`, a weighted mean of the numbers `tᵢ`. By the inequality
between the arithmetic and the geometric mean it is at least `∏ᵢ tᵢ ^ (wᵢ ⟪uᵢ, eⱼ⟫²)`, and the
exponents of `tᵢ` have the sum `wᵢ ‖uᵢ‖² = wᵢ`.

## Main results

* `TopComb.IsUnitDecomposition`: unit vectors and weights with `∑ wᵢ uᵢ ⊗ uᵢ = 1`.
* `TopComb.IsUnitDecomposition.sum_weights`: the sum of the weights is the dimension.
* `TopComb.IsUnitDecomposition.norm_sum_smul_sq_le`: `‖∑ wᵢ aᵢ uᵢ‖² ≤ ∑ wᵢ aᵢ²`.
* `TopComb.IsUnitDecomposition.prod_rpow_le_det`: the inequality for determinants.

## References

* K. Ball, *Volumes of sections of cubes and related problems*, in: Geometric Aspects of
  Functional Analysis (1987–88), Lecture Notes in Math. 1376 (1989), 251–260
* K. Ball, *An elementary introduction to modern convex geometry*, in: Flavors of Geometry, MSRI
  Publications 31 (1997), 1–58
-/

@[expose] public section

open Module Set
open scoped RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- Unit vectors `uᵢ` and weights `wᵢ > 0` with `∑ wᵢ ⟪uᵢ, x⟫ uᵢ = x` for all `x`. -/
structure IsUnitDecomposition (u : ι → E) (w : ι → ℝ) : Prop where
  norm_eq_one : ∀ i, ‖u i‖ = 1
  pos : ∀ i, 0 < w i
  sum_inner_smul : ∀ x, ∑ i, (w i * ⟪u i, x⟫) • u i = x

/-- The linear map `∑ wᵢ tᵢ uᵢ ⊗ uᵢ`, `x ↦ ∑ (wᵢ tᵢ ⟪uᵢ, x⟫) uᵢ`. -/
noncomputable def weightedProjectionSum (u : ι → E) (w t : ι → ℝ) : E →L[ℝ] E :=
  ∑ i, (w i * t i) • (innerSL ℝ (u i)).smulRight (u i)

theorem weightedProjectionSum_apply (u : ι → E) (w t : ι → ℝ) (x : E) :
    weightedProjectionSum u w t x = ∑ i, (w i * t i * ⟪u i, x⟫) • u i := by
  simp [weightedProjectionSum, mul_smul]

theorem inner_weightedProjectionSum (u : ι → E) (w t : ι → ℝ) (x y : E) :
    ⟪y, weightedProjectionSum u w t x⟫ = ∑ i, w i * t i * ⟪u i, x⟫ * ⟪u i, y⟫ := by
  rw [weightedProjectionSum_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, real_inner_comm (u i) y]

theorem isSymmetric_weightedProjectionSum (u : ι → E) (w t : ι → ℝ) :
    (weightedProjectionSum u w t : E →ₗ[ℝ] E).IsSymmetric := fun x y ↦ by
  rw [ContinuousLinearMap.coe_coe, real_inner_comm, inner_weightedProjectionSum,
    inner_weightedProjectionSum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

namespace IsUnitDecomposition

variable {u : ι → E} {w : ι → ℝ}

theorem sum_mul_inner_mul_inner (h : IsUnitDecomposition u w) (x y : E) :
    ∑ i, w i * (⟪u i, x⟫ * ⟪u i, y⟫) = ⟪x, y⟫ := by
  conv_rhs => rw [← h.sum_inner_smul x, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, mul_assoc]

theorem sum_mul_inner_sq (h : IsUnitDecomposition u w) (x : E) :
    ∑ i, w i * ⟪u i, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  simpa [pow_two, real_inner_self_eq_norm_mul_norm] using h.sum_mul_inner_mul_inner x x

/-- The sum of the weights is the dimension. -/
theorem sum_weights [FiniteDimensional ℝ E] (h : IsUnitDecomposition u w) :
    ∑ i, w i = finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have h1 (i) : ∑ j, ⟪u i, b j⟫ ^ 2 = 1 := by
    simpa [h.norm_eq_one, sq_abs] using b.sum_sq_norm_inner_left (u i)
  calc ∑ i, w i = ∑ i, ∑ j, w i * ⟪u i, b j⟫ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, h1, mul_one]
    _ = ∑ j, ∑ i, w i * ⟪u i, b j⟫ ^ 2 := Finset.sum_comm
    _ = finrank ℝ E := by simp [h.sum_mul_inner_sq]

/-- The synthesis map `a ↦ ∑ wᵢ aᵢ uᵢ` has norm at most one for the weighted Euclidean norm. -/
theorem norm_sum_smul_sq_le (h : IsUnitDecomposition u w) (a : ι → ℝ) :
    ‖∑ i, (w i * a i) • u i‖ ^ 2 ≤ ∑ i, w i * a i ^ 2 := by
  set y := ∑ i, (w i * a i) • u i with hy
  have h1 : ∑ i, w i * (a i * ⟪u i, y⟫) = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hy, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, mul_assoc]
  have h2 : 0 ≤ ∑ i, w i * (a i - ⟪u i, y⟫) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (h.pos i).le (sq_nonneg _)
  have h3 : ∑ i, w i * (a i - ⟪u i, y⟫) ^ 2 =
      ∑ i, w i * a i ^ 2 - 2 * ∑ i, w i * (a i * ⟪u i, y⟫) + ∑ i, w i * ⟪u i, y⟫ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h3, h1, h.sum_mul_inner_sq] at h2
  linarith

/-- **Ball's inequality for determinants.** If `∑ wᵢ uᵢ ⊗ uᵢ = 1` with unit vectors `uᵢ`, then
`∏ tᵢ ^ wᵢ ≤ det (∑ wᵢ tᵢ uᵢ ⊗ uᵢ)` for all `tᵢ > 0`. -/
theorem prod_rpow_le_det [FiniteDimensional ℝ E] (h : IsUnitDecomposition u w) {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) : ∏ i, t i ^ w i ≤ (weightedProjectionSum u w t).det := by
  have hs := isSymmetric_weightedProjectionSum u w t
  let b := hs.eigenvectorBasis rfl
  have h1 (j) : ∏ i, t i ^ (w i * ⟪u i, b j⟫ ^ 2) ≤ hs.eigenvalues rfl j := by
    have h2 : hs.eigenvalues rfl j = ∑ i, w i * ⟪u i, b j⟫ ^ 2 * t i := by
      have h3 : ⟪b j, weightedProjectionSum u w t (b j)⟫ = hs.eigenvalues rfl j := by
        have h4 := hs.apply_eigenvectorBasis rfl j
        rw [ContinuousLinearMap.coe_coe] at h4
        change ⟪b j, weightedProjectionSum u w t (hs.eigenvectorBasis rfl j)⟫ = _
        rw [h4]
        change ⟪b j, _ • b j⟫ = _
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
        rfl
      rw [← h3, inner_weightedProjectionSum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2]
    refine Real.geom_mean_le_arith_mean_weighted _ _ _
      (fun i _ ↦ mul_nonneg (h.pos i).le (sq_nonneg _)) ?_ fun i _ ↦ (ht i).le
    rw [h.sum_mul_inner_sq, b.norm_eq_one, one_pow]
  have h2 : (weightedProjectionSum u w t).det = ∏ j, hs.eigenvalues rfl j := by
    simpa using hs.det_eq_prod_eigenvalues rfl
  rw [h2]
  calc ∏ i, t i ^ w i = ∏ i, ∏ j, t i ^ (w i * ⟪u i, b j⟫ ^ 2) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_sum_of_pos (ht i), ← Finset.mul_sum]
        have h3 := b.sum_sq_norm_inner_left (u i)
        simp only [Real.norm_eq_abs, sq_abs, h.norm_eq_one, one_pow] at h3
        rw [h3, mul_one]
    _ = ∏ j, ∏ i, t i ^ (w i * ⟪u i, b j⟫ ^ 2) := Finset.prod_comm
    _ ≤ ∏ j, hs.eigenvalues rfl j := Finset.prod_le_prod₀
        (fun j _ ↦ Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ht i).le _) fun j _ ↦ h1 j

/-- For `tᵢ > 0` the determinant of `∑ wᵢ tᵢ uᵢ ⊗ uᵢ` is positive. -/
theorem det_pos [FiniteDimensional ℝ E] (h : IsUnitDecomposition u w) {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) : 0 < (weightedProjectionSum u w t).det :=
  (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ht i) _).trans_le (h.prod_rpow_le_det ht)

end IsUnitDecomposition

end TopComb
