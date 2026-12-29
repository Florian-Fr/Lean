module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Matrices with polynomial entries at an algebraically independent point

Let `A` be a matrix whose entries are polynomials with rational coefficients. If the value of `A` at
some real point has trivial kernel, then the value of `A` at every point with algebraically
independent coordinates has trivial kernel (`TopComb.eq_zero_of_algebraicIndependent`): the kernel
of a real matrix `B` is trivial if and only if `det (Bᵀ B) ≠ 0`, and `det (Aᵀ A)` is a polynomial
with rational coefficients.
-/

@[expose] public section

open Finset MvPolynomial

namespace TopComb

/-- Let `A` be a matrix of polynomials with rational coefficients whose value at some real point `y`
has trivial kernel. Then its value at a point `x` with algebraically independent coordinates has
trivial kernel. -/
theorem eq_zero_of_algebraicIndependent {σ κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : κ → ι → MvPolynomial σ ℚ) {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) (y : σ → ℝ)
    (hy : ∀ v : ι → ℝ, (∀ k, ∑ i, v i * aeval y (A k i) = 0) → v = 0) {v : ι → ℝ}
    (hv : ∀ k, ∑ i, v i * aeval x (A k i) = 0) : v = 0 := by
  classical
  let B : (σ → ℝ) → Matrix κ ι ℝ := fun z => Matrix.of fun k i => aeval z (A k i)
  let G : Matrix ι ι (MvPolynomial σ ℚ) := (Matrix.of A).transpose * Matrix.of A
  have hB : ∀ (z : σ → ℝ) (v : ι → ℝ), (B z).mulVec v = 0 ↔
      ∀ k, ∑ i, v i * aeval z (A k i) = 0 := by
    intro z v
    simp only [funext_iff, Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.zero_apply, mul_comm]
  have hG : ∀ z : σ → ℝ, aeval z G.det = ((B z).transpose * B z).det := by
    intro z
    have h := RingHom.map_det (aeval z : MvPolynomial σ ℚ →ₐ[ℚ] ℝ).toRingHom G
    refine h.trans (congrArg Matrix.det ?_)
    ext i j
    simp [G, B, Matrix.mul_apply]
  -- the kernels of `B` and of `Bᵀ B` agree
  have h1 : G.det ≠ 0 := by
    intro h0
    have h2 := hG y
    rw [h0, map_zero] at h2
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2.symm
    refine hw (hy w ((hB y w).1 ?_))
    have h3 : dotProduct ((B y).mulVec w) ((B y).mulVec w) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
        hw0, dotProduct_zero]
    exact dotProduct_self_eq_zero.1 h3
  have h2 : ((B x).transpose * B x).det ≠ 0 := by
    rw [← hG x]
    exact fun h => h1 ((algebraicIndependent_iff.1 hx) _ h)
  by_contra hne
  refine h2 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hne, ?_⟩)
  rw [← Matrix.mulVec_mulVec, (hB x v).2 hv, Matrix.mulVec_zero]

end TopComb
