module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rational matching in the odd pentagon projection

The projected boundary block with two cyclically adjacent ones per column
is an isomorphism over the rationals. The explicit inverse solves every
prescribed ridge projection; a linear combination of any actual vectors
with this block realizes the prescribed projection. No matrix-rank or
rational-fill hypothesis is used to assume this local solvability.
-/

noncomputable section

open scoped BigOperators

namespace TopComb.RandomGraph

/-- Explicit solution of the five cyclic equations x_i+x_(i−1)=a_i. -/
def pentagonRationalSolve (a : Fin 5 → ℚ) (i : Fin 5) : ℚ :=
  (a i - a (i+4) + a (i+3) - a (i+2) + a (i+1))/2

theorem pentagonRationalSolve_eq (a : Fin 5 → ℚ) (i : Fin 5) :
    pentagonRationalSolve a i + pentagonRationalSolve a (i+4) = a i := by
  fin_cases i <;> norm_num [pentagonRationalSolve, Fin.add_def] <;> ring

/-- A five-column block with cyclic adjacent incidences realizes every
prescribed rational five-row vector as a linear combination of its columns. -/
theorem exists_pentagon_projection_match {M : Type*} [AddCommGroup M] [Module ℚ M]
    (T : Fin 5 → M) (π : Fin 5 → M →ₗ[ℚ] ℚ)
    (h : ∀ i j, π j (T i) = if j=i ∨ j=i+1 then 1 else 0)
    (a : Fin 5 → ℚ) :
    ∃ x : Fin 5 → ℚ, ∀ j, π j (∑ i, x i • T i) = a j := by
  refine ⟨pentagonRationalSolve a,fun j => ?_⟩
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,h]
  have hs := pentagonRationalSolve_eq a j
  fin_cases j <;> norm_num [Fin.sum_univ_succ, Fin.add_def] at hs ⊢ <;> first | exact hs | (rw [add_comm]; exact hs)

end TopComb.RandomGraph
