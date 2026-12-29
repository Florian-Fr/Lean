module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Generic projections

Over an infinite field, finitely many conditions of the form "these `s` linearly independent vectors
have linearly independent images" and "this nonzero vector has a nonzero image" are satisfied by one
linear map `Kᵈ → Kˢ`. The conditions are the nonvanishing of polynomials in the entries of the
matrix of the map.

* `TopComb.PolynomialMethod.exists_projection`: the existence of such a map, as a matrix.
-/

@[expose] public section

open Finset

namespace TopComb.PolynomialMethod

variable {K : Type*} [Field K] {d s : ℕ}

private theorem exists_det_ne_zero {w : Fin s → Fin d → K} (hw : LinearIndependent K w) :
    ∃ M : Fin s × Fin d → K,
      (Matrix.of fun k i => ∑ j, M (i, j) * w k j).det ≠ 0 := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination K w).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hw))
  refine ⟨fun p => g (Pi.single p.2 1) p.1, ?_⟩
  have h1 : (Matrix.of fun k i => ∑ j, g (Pi.single j 1) i * w k j) = 1 := by
    ext k i
    have h2 : g (w k) = Pi.single k 1 := by
      have := LinearMap.congr_fun hg (Pi.single k 1)
      simpa [Fintype.linearCombination_apply_single] using this
    have h3 : w k = ∑ j, w k j • (Pi.single j 1 : Fin d → K) := by
      rw [← pi_eq_sum_univ' (w k)]
    rw [Matrix.of_apply, Matrix.one_apply, ← Pi.single_apply, Pi.single_comm, ← h2, h3, map_sum,
      Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [← h3, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h1, Matrix.det_one]
  exact one_ne_zero

/-- **Generic projections.** Over an infinite field, for finitely many families of `s` linearly
independent vectors in `Kᵈ` and finitely many nonzero vectors there is a linear map to `Kˢ` that
maps each family to a linearly independent family and each vector to a nonzero vector. -/
theorem exists_projection [Infinite K] [NeZero s] (T : Finset (Fin s → Fin d → K))
    (hT : ∀ w ∈ T, LinearIndependent K w) (U : Finset (Fin d → K)) (hU : ∀ u ∈ U, u ≠ 0) :
    ∃ M : Matrix (Fin s) (Fin d) K, (∀ w ∈ T, LinearIndependent K fun k => M.mulVec (w k)) ∧
      ∀ u ∈ U, M.mulVec u ≠ 0 := by
  classical
  let P : (Fin s → Fin d → K) → MvPolynomial (Fin s × Fin d) K := fun w =>
    (Matrix.of fun k i => ∑ j, MvPolynomial.X (i, j) * MvPolynomial.C (w k j)).det
  let Q : (Fin d → K) → MvPolynomial (Fin s × Fin d) K := fun u =>
    ∑ j, MvPolynomial.X (0, j) * MvPolynomial.C (u j)
  have hPe : ∀ w M, MvPolynomial.eval M (P w) =
      (Matrix.of fun k i => ∑ j, M (i, j) * w k j).det := by
    intro w M
    rw [RingHom.map_det]
    congr 1
    ext k i
    simp
  have hQe : ∀ u M, MvPolynomial.eval M (Q u) = ∑ j, M (0, j) * u j := by
    intro u M
    simp [Q]
  have hP : ∀ w ∈ T, P w ≠ 0 := by
    intro w hw h0
    obtain ⟨M, hM⟩ := exists_det_ne_zero (hT w hw)
    rw [← hPe, h0, map_zero] at hM
    exact hM rfl
  have hQ : ∀ u ∈ U, Q u ≠ 0 := by
    intro u hu h0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hU u hu)
    have := hQe u fun p => if p.2 = j then 1 else 0
    rw [h0, map_zero] at this
    exact hj (by simpa using this.symm)
  have hR : (∏ w ∈ T, P w) * ∏ u ∈ U, Q u ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.2 hP) (prod_ne_zero_iff.2 hQ)
  obtain ⟨M, hM⟩ : ∃ M, MvPolynomial.eval M ((∏ w ∈ T, P w) * ∏ u ∈ U, Q u) ≠ 0 := by
    by_contra! h
    exact hR (MvPolynomial.funext fun M => by rw [h M, map_zero])
  rw [map_mul, map_prod, map_prod] at hM
  refine ⟨Matrix.of fun i j => M (i, j), fun w hw => ?_, fun u hu h0 => ?_⟩
  · have h1 := prod_ne_zero_iff.1 (left_ne_zero_of_mul hM) w hw
    rw [hPe] at h1
    exact Matrix.linearIndependent_rows_of_det_ne_zero h1
  · have h1 := prod_ne_zero_iff.1 (right_ne_zero_of_mul hM) u hu
    rw [hQe] at h1
    exact h1 (congrFun h0 0)

end TopComb.PolynomialMethod
