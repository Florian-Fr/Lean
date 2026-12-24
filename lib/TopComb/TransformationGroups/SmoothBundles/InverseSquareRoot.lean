/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Inverse square roots of positive definite matrices

For a positive definite complex matrix `S` let `inverseSqrt S` be the positive definite matrix `M`
with `M² = S⁻¹`. Then `Mᴴ S M = 1`, `M` depends continuously on `S`, and
`inverseSqrt (uᴴ S u) = uᴴ (inverseSqrt S) u` for unitary matrices `u`. If `S` is the Gram matrix of
a basis of a hermitian vector space, the matrix `M` transforms this basis into an orthonormal one,
in a way which is compatible with the action of the unitary group.
-/

@[expose] public section

noncomputable section

open Matrix Topology
open scoped MatrixOrder ComplexOrder NNReal

namespace TopComb

variable {n : ℕ}

/-- The positive square root of the inverse of a positive definite matrix. -/
def inverseSqrt (S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  CFC.sqrt S⁻¹

theorem isHermitian_inverseSqrt (S : Matrix (Fin n) (Fin n) ℂ) : (inverseSqrt S).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian

/-- `inverseSqrt S` transforms a basis with Gram matrix `S` into an orthonormal basis. -/
theorem conjTranspose_inverseSqrt_mul {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) :
    (inverseSqrt S)ᴴ * S * inverseSqrt S = 1 := by
  have h1 : inverseSqrt S * inverseSqrt S = S⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hS.inv.posSemidef.nonneg
  have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  rw [(isHermitian_inverseSqrt S).eq]
  have h2 : inverseSqrt S * (inverseSqrt S * S) = 1 := by
    rw [← mul_assoc, h1, Matrix.nonsing_inv_mul _ hu]
  exact mul_eq_one_comm.1 h2

theorem inverseSqrt_one : inverseSqrt (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  refine CFC.sqrt_unique (by rw [inv_one, one_mul]) ?_
  exact Matrix.PosSemidef.one.nonneg

/-- Compatibility of the inverse square root with unitary transformations. -/
theorem inverseSqrt_conj {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef)
    {u : Matrix (Fin n) (Fin n) ℂ} (h : u ∈ unitaryGroup (Fin n) ℂ) :
    inverseSqrt (uᴴ * S * u) = uᴴ * inverseSqrt S * u := by
  have hu : u * uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 h
  have hu' : uᴴ * u = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 h
  have h1 : inverseSqrt S * inverseSqrt S = S⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hS.inv.posSemidef.nonneg
  refine CFC.sqrt_unique ?_ ?_
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hu',
      Matrix.inv_eq_left_inv hu]
    calc _ = uᴴ * inverseSqrt S *
          (u * uᴴ) * inverseSqrt S *
            u := by simp only [mul_assoc]
      _ = _ := by rw [hu, mul_one, ← h1]; simp only [mul_assoc]
  · exact ((Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).conjTranspose_mul_mul_same _).nonneg

open scoped Matrix.Norms.L2Operator in
/-- The inverse square root is continuous on the positive definite matrices. -/
theorem continuous_inverseSqrt {X : Type*} [TopologicalSpace X] {S : X → Matrix (Fin n) (Fin n) ℂ}
    (hS : Continuous S) (hpos : ∀ x, (S x).PosDef) : Continuous fun x => inverseSqrt (S x) := by
  have h1 : Continuous fun x => (S x)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hu : IsUnit (S x).det := (Matrix.isUnit_iff_isUnit_det _).1 (hpos x).isUnit
    refine ContinuousAt.comp (g := fun A : Matrix (Fin n) (Fin n) ℂ => A⁻¹) ?_ hS.continuousAt
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu.ne_zero
  simp only [inverseSqrt, CFC.sqrt_eq_cfc]
  exact h1.cfc_nnreal_of_mem_nhdsSet (s := Set.univ) NNReal.sqrt Filter.univ_mem
    (fun x => (hpos x).inv.posSemidef.nonneg) NNReal.continuous_sqrt.continuousOn

end TopComb
