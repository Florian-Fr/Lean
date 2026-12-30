module

public import TopComb.SimplicialResistance.Chains
public import TopComb.SimplicialResistance.Principles
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Thomson's principle and Foster's theorem for weighted simplicial complexes

Theorems 7.2 and 9.2 of arXiv:2511.10749 apply to the ordinary weighted simplicial
boundary in every degree. Using the orthonormal basis of normalized simplices gives the
matrix formula in Corollary 9.4.
-/

@[expose] public section

noncomputable section

open LinearMap Module TopComb.Laplacian
open scoped Matrix

namespace TopComb.SimplicialResistance

variable {V : Type*} [Fintype V] [LinearOrder V] {K : Set (Finset V)} (W : FaceWeight K)

/-- Theorem 7.2 of arXiv:2511.10749 for weighted simplicial chains. -/
theorem thomson_chains (p : ℕ) {x : Chains K (p + 1)} {b : Chains K p}
    (h : Solves (boundary W p) x b) :
    resistance (boundary W p) x = power x ∧
    IsLeast (power '' {y | boundary W p y = b}) (power x) :=
  thomson h

/-- Theorem 9.2, Equation (46) of arXiv:2511.10749 for weighted simplicial chains.
The count of faces with `p` vertices is `n_{p-1}`, with `n_{-1} = 0`. -/
theorem foster_eigenvalues_chains (p : ℕ) :
    (∑ i, resistanceEigenvalues (boundary W p) i) =
      (finrank ℝ (range (boundary W p).adjoint) : ℝ) ∧
    finrank ℝ (range (boundary W p).adjoint) =
      (faces K p).card - finrank ℝ (ker (boundary W p).adjoint) := by
  rw [← finrank_chains K p]
  exact foster_eigenvalues (boundary W p)

/-- Theorem 9.2, Equation (47) of arXiv:2511.10749 for any orthonormal basis of
the space of weighted simplicial chains. -/
theorem foster_basis_chains (p : ℕ) {ι : Type*} [Fintype ι]
    (a : OrthonormalBasis ι ℝ (Chains K (p + 1))) :
    (∑ i, inner ℝ (resistanceOperator (boundary W p) (a i)) (a i)) =
      (finrank ℝ (range (boundary W p).adjoint) : ℝ) ∧
    finrank ℝ (range (boundary W p).adjoint) =
      (faces K p).card - finrank ℝ (ker (boundary W p).adjoint) := by
  rw [← finrank_chains K p]
  exact foster_basis (boundary W p) a

theorem resistance_degree_zero (x : Chains K 1) : resistance (boundary W 0) x = 0 := by
  rw [boundary_zero]
  simp [resistance, form, resistanceOperator]

/-- The incidence matrix `B_p` of §2.4 of arXiv:2511.10749 in the standard basis. -/
def incidence (K : Set (Finset V)) (p : ℕ) : Matrix (faces K p) (faces K (p + 1)) ℝ :=
  Matrix.of fun t s => SetChain.bdFace ℝ s.val t.val

theorem normalizedBoundary_eq (p : ℕ) :
    normalizedBoundary W p =
      Matrix.diagonal (fun t : faces K p => (Real.sqrt (W t.val))⁻¹) *
        incidence K p * Matrix.diagonal (fun s : faces K (p + 1) => Real.sqrt (W s.val)) := by
  ext t s
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

theorem rank_adjoint_boundary (p : ℕ) :
    finrank ℝ (range (boundary W p).adjoint) = (incidence K p)ᵀ.rank := by
  rw [finrank_range_adjoint, Matrix.rank_transpose, boundary,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.rank_eq_finrank_range_toLin,
    normalizedBoundary_eq, Matrix.rank_mul_eq_left_of_isUnit_det,
    Matrix.rank_mul_eq_right_of_isUnit_det]
  · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ =>
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (weight_pos W t))
  · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun s _ => Real.sqrt_ne_zero'.mpr (weight_pos W s)

/-- Remark 6.8(2) of arXiv:2511.10749. Resistance of the normalized simplex is
the weight times resistance of the standard simplex. -/
theorem resistance_normalized (p : ℕ) (s : faces K (p + 1)) :
    resistance (boundary W p) (EuclideanSpace.basisFun _ ℝ s) =
      W s.val * resistance (boundary W p) (simplex W s) := by
  rw [← normalize_simplex W s]
  unfold resistance
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sq_sqrt (weight_pos W s).le]

/-- Corollary 9.4 of arXiv:2511.10749. The weighted sum of simplex resistances is
the rank of the transpose of the ordinary boundary matrix. -/
theorem foster_matrix (p : ℕ) :
    (∑ s : faces K (p + 1), W s.val * resistance (boundary W p) (simplex W s)) =
      ((incidence K p)ᵀ.rank : ℝ) ∧
    (incidence K p)ᵀ.rank =
      (faces K p).card - finrank ℝ (ker (incidence K p)ᵀ.toLin') := by
  constructor
  · have h := (foster_basis_chains W p (EuclideanSpace.basisFun _ ℝ)).1
    rw [rank_adjoint_boundary] at h
    exact (Finset.sum_congr rfl fun s _ => (resistance_normalized W p s).symm).trans h
  · have h := (incidence K p)ᵀ.toLin'.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_coe] at h
    rw [← h, Nat.add_sub_cancel]
    rfl

end TopComb.SimplicialResistance
