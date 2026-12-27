module

public import TopComb.Convex.Ellipsoids
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Chapter 13: Ellipsoids

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.4, p. 325, and Exercise 13.4.1, p. 328.
-/

public section

open Metric Module MeasureTheory TopComb

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- The linear map of a matrix. -/
private noncomputable abbrev lin (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A

private theorem det_lin (A : Matrix (Fin n) (Fin n) ℝ) : (lin A).det = A.det := by
  have h : ((lin A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A := by
    rw [lin, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin]

private theorem ofLp_lin (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin A x).ofLp = A.mulVec x.ofLp := rfl

/-- **Ellipsoids** (p. 325) are the images of the unit ball of `ℝ^n` under the maps `x ↦ A x + c`
with a nonsingular matrix `A` and a vector `c`. -/
theorem page_325_ellipsoid (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsEllipsoid E ↔ ∃ (A : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)), A.det ≠ 0 ∧
      E = (fun x ↦ Matrix.toEuclideanLin A x + c) '' closedBall 0 1 := by
  constructor
  · rintro ⟨c, T, rfl⟩
    obtain ⟨A, hA⟩ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).surjective
      (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    change lin A = _ at hA
    refine ⟨A, c, ?_, ?_⟩
    · rw [← det_lin, hA]
      exact (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
    · refine Set.image_congr fun x _ ↦ ?_
      rw [← hA]
      exact add_comm _ _
  · rintro ⟨A, c, hA, rfl⟩
    have h := isEllipsoid_affineEllipsoid c (T := lin A) (by rwa [det_lin])
    convert h using 1
    exact Set.image_congr fun x _ ↦ add_comm _ _

private theorem sum_basisFun (a : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, x - 0⟫ ^ 2 / a i ^ 2 = ∑ i, x i ^ 2 / a i ^ 2 := by
  simp [EuclideanSpace.inner_single_left]

/-- **Formula (13.3)** (p. 325). For `a_1, …, a_n > 0` the image of the unit ball under the diagonal
matrix with the entries `a_i` is the ellipsoid `∑ x_i² / a_i² ≤ 1`, and its volume is
`a_1 ⋯ a_n vol(B^n)`. -/
theorem formula_13_3 {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    Matrix.toEuclideanLin (Matrix.diagonal a) '' closedBall 0 1 =
        {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i ^ 2 / a i ^ 2 ≤ 1} ∧
      IsEllipsoid {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i ^ 2 / a i ^ 2 ≤ 1} ∧
      volume {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i ^ 2 / a i ^ 2 ≤ 1} =
        ENNReal.ofReal (∏ i, a i) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h1 : ⇑(Matrix.toEuclideanLin (Matrix.diagonal a)) =
      ⇑(diagonalMap (EuclideanSpace.basisFun (Fin n) ℝ) a) := by
    ext x i
    have h := inner_diagonalMap (EuclideanSpace.basisFun (Fin n) ℝ) a x i
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one,
      one_mul] at h
    rw [h, ofLp_lin, Matrix.mulVec_diagonal]
  have h2 := affineEllipsoid_diagonalMap 0 (EuclideanSpace.basisFun (Fin n) ℝ) ha
  have h3 := volume_semiaxes 0 (EuclideanSpace.basisFun (Fin n) ℝ) ha
  simp only [sum_basisFun] at h2 h3
  refine ⟨?_, ?_, h3⟩
  · rw [← h2, h1, affineEllipsoid]
    simp
  · rw [← h2]
    refine isEllipsoid_affineEllipsoid 0 ?_
    rw [det_diagonalMap]
    exact (Finset.prod_pos fun i _ ↦ ha i).ne'

/-- **The normal form of an ellipsoid** (p. 325). A translation that takes the centre to the origin,
followed by a linear isometry, takes every ellipsoid to an ellipsoid `∑ x_i² / a_i² ≤ 1` with
semiaxes `a_1, …, a_n > 0`. -/
theorem page_325_normal_form {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsEllipsoid E) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (a : Fin n → ℝ), (∀ i, 0 < a i) ∧
        (fun x ↦ R (x - c)) '' E = {x | ∑ i, x i ^ 2 / a i ^ 2 ≤ 1} := by
  obtain ⟨c, b, a, ha, rfl⟩ := isEllipsoid_iff_exists_semiaxes.1 hE
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n := finCongr (by simp)
  let b' : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b.reindex e
  refine ⟨c, b'.repr, a ∘ e.symm, fun i ↦ ha _, ?_⟩
  ext y
  have key (x : EuclideanSpace ℝ (Fin n)) : ∑ i, (b'.repr x) i ^ 2 / (a ∘ e.symm) i ^ 2 =
      ∑ i, ⟪b i, x⟫ ^ 2 / a i ^ 2 := by
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [b', b'.repr_apply_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key (x - c)).trans_le hx
  · intro hy
    refine ⟨b'.repr.symm y + c, ?_, by simp⟩
    change ∑ i, ⟪b i, b'.repr.symm y + c - c⟫ ^ 2 / a i ^ 2 ≤ 1
    rw [add_sub_cancel_right, ← key, LinearIsometryEquiv.apply_symm_apply]
    exact hy

/-- **Exercise 13.4.1** (p. 328). Let `E` be the image of the unit ball under a nonsingular matrix
`A`. Then `E = {x | xᵀ B x ≤ 1}` with the positive definite matrix `B = (A Aᵀ)⁻¹`. There is an
orthogonal matrix `T` such that `T B Tᵀ` is a diagonal matrix with entries `λ_i > 0`, and `T` takes
`E` to the ellipsoid `∑ λ_i x_i² ≤ 1` with the semiaxes `λ_i^(-1/2)`. -/
theorem exercise_13_4_1 {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    Matrix.toEuclideanLin A '' closedBall 0 1 =
        {x | x.ofLp ⬝ᵥ (A * A.transpose)⁻¹.mulVec x.ofLp ≤ 1} ∧
      (A * A.transpose)⁻¹.PosDef ∧
      ∃ T ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ l : Fin n → ℝ, (∀ i, 0 < l i) ∧
        T * (A * A.transpose)⁻¹ * T.transpose = Matrix.diagonal l ∧
        Matrix.toEuclideanLin T '' (Matrix.toEuclideanLin A '' closedBall 0 1) =
          {x | ∑ i, x i ^ 2 / (√(l i))⁻¹ ^ 2 ≤ 1} := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hB : (A * A.transpose)⁻¹ = A⁻¹.transpose * A⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hpos : (A * A.transpose)⁻¹.PosDef := by
    have h : (A * A.conjTranspose).PosDef :=
      Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det A).2 hu))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.inv
  have hquad (x : Fin n → ℝ) : x ⬝ᵥ (A * A.transpose)⁻¹.mulVec x =
      A⁻¹.mulVec x ⬝ᵥ A⁻¹.mulVec x := by
    rw [hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hnorm (x : EuclideanSpace ℝ (Fin n)) : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hE : Matrix.toEuclideanLin A '' closedBall 0 1 =
      {x | x.ofLp ⬝ᵥ (A * A.transpose)⁻¹.mulVec x.ofLp ≤ 1} := by
    ext y
    simp only [Set.mem_ofPred_eq, hquad]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [ofLp_lin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu,
        Matrix.one_mulVec, hnorm]
      exact pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
    · intro h
      refine ⟨WithLp.toLp 2 (A⁻¹.mulVec y.ofLp), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← hnorm]
        exact h
      · apply (WithLp.ofLp_injective 2)
        rw [ofLp_lin, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu,
          Matrix.one_mulVec]
  refine ⟨hE, hpos, ?_⟩
  set B := (A * A.transpose)⁻¹
  let U : Matrix (Fin n) (Fin n) ℝ := hpos.1.eigenvectorUnitary
  have hUU : U.transpose * U = 1 := by
    have h := Unitary.coe_star_mul_self hpos.1.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUU' : U * U.transpose = 1 := mul_eq_one_comm.1 hUU
  have hdiag : U.transpose * B * U = Matrix.diagonal hpos.1.eigenvalues := by
    have h := hpos.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  refine ⟨U.transpose, (Matrix.mem_orthogonalGroup_iff _ _).2 (by
      rw [Matrix.transpose_transpose, hUU]), hpos.1.eigenvalues, hpos.eigenvalues_pos, by
      rwa [Matrix.transpose_transpose], ?_⟩
  have hsum (y : EuclideanSpace ℝ (Fin n)) :
      ∑ i, y i ^ 2 / (√(hpos.1.eigenvalues i))⁻¹ ^ 2 =
        U.mulVec y.ofLp ⬝ᵥ B.mulVec (U.mulVec y.ofLp) := by
    have h1 : U.mulVec y.ofLp ⬝ᵥ B.mulVec (U.mulVec y.ofLp) =
        y.ofLp ⬝ᵥ (U.transpose * B * U).mulVec y.ofLp := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y.ofLp,
        Matrix.vecMul_transpose]
    rw [h1, hdiag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal, inv_pow, Real.sq_sqrt (hpos.eigenvalues_pos i).le, div_inv_eq_mul]
    ring
  rw [hE]
  ext y
  simp only [Set.mem_ofPred_eq, hsum]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [ofLp_lin, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
  · intro h
    refine ⟨WithLp.toLp 2 (U.mulVec y.ofLp), h, ?_⟩
    apply WithLp.ofLp_injective 2
    rw [ofLp_lin, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]

end LecturesOnDiscreteGeometry
