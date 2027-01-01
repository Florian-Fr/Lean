module

public import TopComb.ChainOpt.Uniform

/-!
# An obstruction to the local test for total homology

Conjecture 5.1 asks whether dimension inequalities on consecutive
triples imply equality with the Euler bound. The first four and last
four degrees of this length-seven example each force homology.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- Dimensions 1, 1, 2, 1, 1, 2, 1, 1. -/
def seven (i : ℕ) := if i = 2 ∨ i = 5 then 2 else 1

/-- The inequalities of Conjecture 5.1, including the zero exterior spaces. -/
def LocalTest (n : ℕ) (a : ℕ → ℕ) :=
  ∀ i ≤ n, a i ≤ (if i = 0 then 0 else a (i-1)) + (if i = n then 0 else a (i+1))

theorem seven_test : LocalTest 7 seven := by
  intro i hi
  unfold seven
  split_ifs <;> omega

theorem seven_euler : euler 7 seven = 0 := by
  simp [euler,seven,sum_range_succ]

theorem seven_forced (h : Feasible 7 seven r) :
    1 ≤ betti seven r 0 + betti seven r 2 ∧ 1 ≤ betti seven r 5 + betti seven r 7 := by
  have h₀ := h.1
  have h₁ := h.2.2 1 (by decide)
  have h₃ := h.2.2 3 (by decide)
  have h₄ := h.2.2 4 (by decide)
  have h₆ := h.2.2 6 (by decide)
  have h₈ := h.2.1
  simp only [betti] at *
  simp [seven] at *
  omega

theorem seven_bound (h : Feasible 7 seven r) : 2 ≤ total 7 seven r := by
  have he := seven_forced h
  simp [total,sum_range_succ]
  omega

/-- All admissible ranks miss the Euler bound for these dimensions. -/
theorem obstruction :
    LocalTest 7 seven ∧ (∃ r, Maximum 7 seven r) ∧
      ∀ r, Feasible 7 seven r → (euler 7 seven).natAbs < total 7 seven r := by
  refine ⟨seven_test,maximum_exists _ _,fun r h => ?_⟩
  rw [seven_euler]
  exact lt_of_lt_of_le (by decide) (seven_bound h)

end TopComb.ChainOpt
