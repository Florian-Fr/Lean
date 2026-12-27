module

public import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Lecture 1: the Farkas lemmas I and II

G. M. Ziegler, *Lectures on Polytopes*, Propositions 1.7 and 1.8, pp. 40–41.

A row vector `c` is a function on the set of the rows, and `c ᵥ* A` is the product `cA`. `Xor` says
that exactly one of the two alternatives holds.
-/

public section

open Matrix

namespace LecturesOnPolytopes

variable {m d : ℕ}

/-- **Proposition 1.7** (p. 40), the Farkas lemma for the solvability of a system of inequalities.
Either `A x ≤ z` has a solution, or there is a row vector `c ≥ 0` with `c A = 0` and `c z < 0`, but
not both. -/
theorem proposition_1_7 (A : Matrix (Fin m) (Fin d) ℝ) (z : Fin m → ℝ) :
    Xor (∃ x : Fin d → ℝ, A *ᵥ x ≤ z) (∃ c : Fin m → ℝ, 0 ≤ c ∧ c ᵥ* A = 0 ∧ c ⬝ᵥ z < 0) := by
  simpa only [mulVec_transpose] using xor_exists_mulVec_le A z

/-- **Proposition 1.8** (p. 41), the Farkas lemma for nonnegative solutions of a system of
equations. Either `A x = z` has a solution `x ≥ 0`, or there is a row vector `c` with `c A ≥ 0` and
`c z < 0`, but not both. -/
theorem proposition_1_8 (A : Matrix (Fin m) (Fin d) ℝ) (z : Fin m → ℝ) :
    Xor (∃ x : Fin d → ℝ, A *ᵥ x = z ∧ 0 ≤ x) (∃ c : Fin m → ℝ, 0 ≤ c ᵥ* A ∧ c ⬝ᵥ z < 0) := by
  have h := xor_exists_nonneg_mulVec_eq A z
  simp only [mulVec_transpose, dotProduct_comm z] at h
  simpa only [and_comm (a := _ = z)] using h

end LecturesOnPolytopes
