module

public import Mathlib.Computability.Primrec.List

/-!
# Counter programs for the word problem

A loop tests its counter and, when it is positive, decrements it before executing
the body. A program mentions only finitely many of the available registers.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Function

abbrev Store := ℕ → ℕ

def input (n : ℕ) : Store := update (fun _ => 0) 0 n

inductive Cmd
  | skip
  | inc (i : ℕ)
  | seq (a b : Cmd)
  | loop (i : ℕ) (body : Cmd)

/-- Terminating executions of counter programs. -/
inductive Exec : Cmd → Store → Store → Prop
  | skip (s : Store) : Exec .skip s s
  | inc (i : ℕ) (s : Store) : Exec (.inc i) s (update s i (s i + 1))
  | seq {a b : Cmd} {s t u : Store} : Exec a s t → Exec b t u → Exec (.seq a b) s u
  | zero {i : ℕ} {b : Cmd} {s : Store} : s i = 0 → Exec (.loop i b) s s
  | step {i : ℕ} {b : Cmd} {s t u : Store} : 0 < s i →
      Exec b (update s i (s i - 1)) t → Exec (.loop i b) t u → Exec (.loop i b) s u

theorem Exec.unique {c : Cmd} {s t u : Store} (h : Exec c s t) (h' : Exec c s u) : t = u := by
  induction h generalizing u with
  | skip | inc => cases h'; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h' with
    | seq h₁ h₂ =>
      obtain rfl := ih₁ h₁
      exact ih₂ h₂
  | zero h =>
    cases h' with
    | zero => rfl
    | step hp => exact (Nat.ne_of_gt hp h).elim
  | step hp _ _ ih₁ ih₂ =>
    cases h' with
    | zero h => exact (Nat.ne_of_gt hp h).elim
    | step _ h₁ h₂ =>
      obtain rfl := ih₁ h₁
      exact ih₂ h₂

end NeuralCodes.Counter
