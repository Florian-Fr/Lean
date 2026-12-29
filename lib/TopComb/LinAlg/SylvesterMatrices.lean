module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Hadamard matrices of Sylvester

`TopComb.sylvesterMatrix e` is the Hadamard matrix of order `2 ^ e` that is obtained from the matrix
of order one by `e` Kronecker products with the matrix with the rows `(1, 1)` and `(1, -1)`.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace TopComb

/-- The Hadamard matrix of order two with the rows `(1, 1)` and `(1, -1)`. -/
def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

theorem isHadamard_hadamardTwo : hadamardTwo.IsHadamard := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    fin_cases i <;> fin_cases j <;> simp [hadamardTwo]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Sylvester's matrices** of order `2 ^ e`: the iterated Kronecker products of the matrix of
order two. -/
def sylvesterMatrix : (e : ℕ) → Matrix (Fin (2 ^ e)) (Fin (2 ^ e)) ℝ
  | 0 => 1
  | e + 1 => reindex finProdFinEquiv finProdFinEquiv (sylvesterMatrix e ⊗ₖ hadamardTwo)

/-- **Sylvester's matrices are Hadamard matrices**; so there is a Hadamard matrix of order `2 ^ e`
for every `e`. -/
theorem isHadamard_sylvesterMatrix (e : ℕ) : (sylvesterMatrix e).IsHadamard := by
  induction e with
  | zero =>
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have : i = j := Subsingleton.elim (α := Fin 1) i j
      rw [sylvesterMatrix, this, one_apply_eq]
      exact one_mem _
    all_goals simp [sylvesterMatrix]
  | succ e ih => exact (ih.kronecker isHadamard_hadamardTwo).reindex _ _

end TopComb
