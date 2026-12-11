module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Finite weighted variance and the sharp diameter estimate

The variance is half the weighted sum of all pairwise squared distances.
Removing the diagonal retains the factor `1 - ∑ i, w i ^ 2`. Together with
Cauchy--Schwarz and a bound on the number of points, this yields the optimal
dimension-dependent constant in the convex-hull proximity lemma.
-/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace TopComb.Convex

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expanding squared distance around a weighted barycenter. No sign condition
on the weights is required for this algebraic identity. -/
theorem weighted_sq_norm_sub (w : ι → ℝ) (v : ι → E)
    (hw : ∑ i, w i = 1) {y : E} (hy : ∑ i, w i • v i = y) (z : E) :
    (∑ i, w i * ‖v i - z‖ ^ 2) =
      (∑ i, w i * ‖v i‖ ^ 2) - 2 * ⟪y, z⟫_ℝ + ‖z‖ ^ 2 := by
  have hinner : ∑ i, w i * ⟪v i, z⟫_ℝ = ⟪y, z⟫_ℝ := by
    rw [← hy, sum_inner]
    simp only [real_inner_smul_left]
  calc
    (∑ i, w i * ‖v i - z‖ ^ 2) =
        ∑ i, (w i * ‖v i‖ ^ 2 - 2 * (w i * ⟪v i, z⟫_ℝ) + w i * ‖z‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_real]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hw, hinner, one_mul]

/-- The finite weighted variance identity. -/
theorem weighted_variance (w : ι → ℝ) (v : ι → E)
    (hw : ∑ i, w i = 1) {y : E} (hy : ∑ i, w i • v i = y) :
    (∑ i, w i * ‖v i - y‖ ^ 2) = (∑ i, w i * ‖v i‖ ^ 2) - ‖y‖ ^ 2 := by
  rw [weighted_sq_norm_sub w v hw hy y, real_inner_self_eq_norm_sq]
  ring

/-- The parallel-axis identity for finite weighted barycenters. -/
theorem weighted_parallel_axis (w : ι → ℝ) (v : ι → E)
    (hw : ∑ i, w i = 1) {y : E} (hy : ∑ i, w i • v i = y) (z : E) :
    (∑ i, w i * ‖v i - z‖ ^ 2) = ‖y - z‖ ^ 2 + ∑ i, w i * ‖v i - y‖ ^ 2 := by
  rw [weighted_sq_norm_sub w v hw hy z, weighted_variance w v hw hy, norm_sub_sq_real]
  ring

/-- The sum of pairwise squared distances is twice the weighted variance. -/
theorem weighted_pairwise_sq_dist (w : ι → ℝ) (v : ι → E)
    (hw : ∑ i, w i = 1) {y : E} (hy : ∑ i, w i • v i = y) :
    (∑ i, ∑ j, w i * w j * dist (v i) (v j) ^ 2) =
      2 * ∑ i, w i * ‖v i - y‖ ^ 2 := by
  have hinner : ∑ i, w i * ⟪y, v i⟫_ℝ = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hy, inner_sum]
    simp only [real_inner_smul_right]
  calc
    (∑ i, ∑ j, w i * w j * dist (v i) (v j) ^ 2) =
        ∑ i, w i * ∑ j, w j * ‖v j - v i‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [dist_comm, dist_eq_norm]
      ring
    _ = ∑ i, w i * ((∑ j, w j * ‖v j‖ ^ 2) - 2 * ⟪y, v i⟫_ℝ + ‖v i‖ ^ 2) := by
      simp_rw [weighted_sq_norm_sub w v hw hy]
    _ = 2 * ((∑ i, w i * ‖v i‖ ^ 2) - ‖y‖ ^ 2) := by
      simp only [mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
      have ht : (∑ i, w i * (2 * ⟪y, v i⟫_ℝ)) = 2 * ‖y‖ ^ 2 := by
        calc
          _ = 2 * ∑ i, w i * ⟪y, v i⟫_ℝ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = _ := by rw [hinner]
      rw [ht]
      ring
    _ = _ := by rw [weighted_variance w v hw hy]

/-- Removing the diagonal from the pairwise-distance identity retains the
sum of the squared weights, which is needed for the sharp dimension factor. -/
theorem weighted_variance_le_diameter (w : ι → ℝ) (v : ι → E)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {y : E}
    (hy : ∑ i, w i • v i = y) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiam : ∀ i j, dist (v i) (v j) ≤ ε) :
    (∑ i, w i * ‖v i - y‖ ^ 2) ≤ ε ^ 2 / 2 * (1 - ∑ i, w i ^ 2) := by
  classical
  have hbound :
      (∑ i, ∑ j, w i * w j * dist (v i) (v j) ^ 2) ≤
        ∑ i, ∑ j, if i = j then 0 else w i * w j * ε ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij]
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ dist_nonneg hε).2 (hdiam i j)) (mul_nonneg (hw0 i) (hw0 j))
  have hrow (i : ι) : (∑ j, if i = j then 0 else w i * w j * ε ^ 2) =
      w i * ε ^ 2 - w i ^ 2 * ε ^ 2 := by
    calc
      _ = ∑ j, (w i * w j * ε ^ 2 - if i = j then w i ^ 2 * ε ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          simp [sq]
        · simp [hij]
      _ = (∑ j, w i * w j * ε ^ 2) - w i ^ 2 * ε ^ 2 := by
        rw [Finset.sum_sub_distrib]
        simp
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hw, mul_one]
  have htotal : (∑ i, ∑ j, if i = j then 0 else w i * w j * ε ^ 2) =
      ε ^ 2 * (1 - ∑ i, w i ^ 2) := by
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw]
    ring
  rw [weighted_pairwise_sq_dist w v hw hy, htotal] at hbound
  linarith

/-- Cauchy--Schwarz gives a lower bound for squared barycentric weights. -/
theorem inv_le_sum_sq_of_card_le (w : ι → ℝ) (hw : ∑ i, w i = 1)
    {m : ℕ} (hm : 0 < m) (hcard : Fintype.card ι ≤ m) :
    1 / (m : ℝ) ≤ ∑ i, w i ^ 2 := by
  have hCS : 1 ≤ (Fintype.card ι : ℝ) * ∑ i, w i ^ 2 := by
    simpa only [hw, one_pow, Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w))
  have hnonneg : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hle : (Fintype.card ι : ℝ) * (∑ i, w i ^ 2) ≤
      (m : ℝ) * ∑ i, w i ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnonneg
  apply (div_le_iff₀ (by exact_mod_cast hm : 0 < (m : ℝ))).2
  nlinarith

end TopComb.Convex
