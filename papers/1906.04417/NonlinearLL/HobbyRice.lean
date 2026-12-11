module

public import TopComb.HobbyRice.Theorem

@[expose] public section

/-!
# Theorem 1.1: the Hobby–Rice theorem

The paper cites the Hobby–Rice theorem. The proof (Pinkus's construction from Borsuk–Ulam) is
general and lives in the shared library: `TopComb.hobby_rice_sign` in
`lib/TopComb/HobbyRice/Theorem.lean`. This file restates the theorem in the paper's form.
-/

open MeasureTheory

namespace NonlinearLL

/-- Theorem 1.1 (Hobby–Rice). For `n` real functions integrable on `[0,1]` there is a measurable
`h : ℝ → ℝ` with values `1` and `-1` and at most `n` sign changes on `[0,1]` such that every
`f j * h` is integrable on `[0,1]` with integral zero. This includes `n = 0`. -/
theorem theorem_1_1 (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ x, h x = 1 ∨ h x = -1) ∧
      TopComb.AtMostSignChanges h n ∧
      ∀ j, IntervalIntegrable (fun x => f j x * h x) volume 0 1 ∧
        (∫ x in (0 : ℝ)..1, f j x * h x) = 0 :=
  TopComb.hobby_rice_sign n f hf

end NonlinearLL
