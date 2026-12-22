module

public import NeuralCodes.SatTest
public import NeuralCodes.DrivenScan
import Mathlib.Tactic.DeriveFintype

/-!
# Checking one literal with a pair of cursors

The main cursor skips to the selected literal. Every two ones in the literal advance
a second cursor once. In the header this checks that a variable index is in range.
On the certificate the remaining parity must agree with the assignment bit.
-/

@[expose] public section

namespace NeuralCodes.Cook.Cert

open NeuralCodes.Stack

private inductive Phase
  | start
  | read (blocks : Fin 3) (odd : Bool)
  | done (odd : Bool)
  | fail
  deriving Fintype

/-- The true mode checks the assignment, the false mode checks the index. -/
private def value (mode : Bool) (n : ℕ) (y : Tape) : Prop :=
  if mode then y[n / 2]? = some (some (decide (n % 2 = 1))) else n / 2 < lead y

private theorem value_end (mode r : Bool) (y : Tape) :
    value mode r.toNat y ↔ y.head? = some (some (if mode then r else true)) := by
  cases mode <;> cases r <;> rcases y with _ | ⟨_ | (_ | _), _⟩ <;>
    simp [value, lead]

private theorem value_two (mode : Bool) (n : ℕ) (y : Tape) :
    value mode (n + 2) y ↔
      (mode = true ∨ y.head? = some (some true)) ∧ value mode n y.tail := by
  cases mode with
  | true =>
    simp [value, List.getElem?_tail, Nat.add_div_right, Nat.add_mod_right]
  | false =>
    rcases y with _ | ⟨_ | (_ | _), _⟩ <;> simp [value, lead, Nat.add_div_right]

private def advance (mode : Bool) (h : Option (Option Bool)) : Phase × Bool :=
  if mode = true ∨ h = some (some true) then (.read 0 false, true) else (.fail, false)

private def step (mode : Bool) (k : Fin 3) (a : Phase) (b : Option Bool)
    (h : Option (Option Bool)) : Phase × Bool :=
  match a with
  | .start => (.read k false, mode)
  | .fail => (.fail, false)
  | .done r => (.done r, false)
  | .read j r =>
    if j = 0 then
      if b = some true then
        if r then advance mode h else (.read 0 true, false)
      else (.done r, false)
    else if b = some true then (.read j r, false)
    else (.read ⟨j.val - 1, by omega⟩ r, false)

private def spec (mode : Bool) (k : Fin 3) (a : Phase) (l y : Tape) : Prop :=
  match a with
  | .start => l ≠ [] ∧ value mode (entry l k) (if mode then y.tail else y)
  | .fail => False
  | .done r => value mode r.toNat y
  | .read j r => value mode (lead (skip^[j.val] l) + r.toNat) y

private def finish (mode : Bool) (a : Phase) (h : Option (Option Bool)) : Prop :=
  match a with
  | .read _ r | .done r => h = some (some (if mode then r else true))
  | _ => False

private theorem finish_spec (mode : Bool) (k : Fin 3) (a : Phase) (y : Tape) :
    spec mode k a [] y ↔ finish mode a y.head? := by
  have h : skip [] = [] := rfl
  cases a <;> simp [spec, finish, Function.iterate_fixed h, lead, value_end]

private theorem step_spec (mode : Bool) (k : Fin 3) (a : Phase) (b : Option Bool)
    (l y : Tape) :
    spec mode k a (b :: l) y ↔
      let t := step mode k a b y.head?
      spec mode k t.1 l (if t.2 then y.tail else y) := by
  cases a with
  | start => simp [step, spec, entry]; rfl
  | fail => rfl
  | done => rfl
  | read j r =>
    by_cases hj : j = 0
    · subst j
      rcases b with _ | (_ | _)
      · simp [step, spec, lead]
      · simp [step, spec, lead]
      cases r with
      | false => simp [step, spec, lead]
      | true =>
        rw [show spec mode k (.read 0 true) (some true :: l) y =
          value mode (lead l + 2) y from rfl, value_two]
        by_cases hy : mode = true ∨ y.head? = some (some true) <;>
          simp [step, advance, hy, spec]
    · have hpos : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hskip : ∀ t, skip^[j.val] t = skip^[j.val - 1] (skip t) := by
        intro t
        conv => lhs; rw [show j.val = (j.val - 1).succ by omega]
        rw [Function.iterate_succ_apply]
      rcases b with _ | (_ | _) <;> simp [step, spec, hj, hskip, skip]

private theorem test_literal (mode : Bool) (k : Fin 3) : Tests (fun _ => False)
    (fun x : Option Bool → Tape => spec mode k .start (x none) (x (some mode))) :=
  tests_drive_invariant (I := Bool)
    (fun a b h => let t := step mode k a b (h mode); (t.1, fun _ => t.2)) .start
    (fun a l ys => spec mode k a l (ys mode)) (fun a h => finish mode a (h mode))
    (fun a ys => finish_spec mode k a (ys mode))
    (fun a b l ys => step_spec mode k a b l (ys mode))

/-- Compare the selected variable index with the unary variable count. -/
theorem test_bounds (k : Fin 3) : Tests (fun _ => False)
    (fun x : Option Bool → Tape => x none ≠ [] ∧ InBounds (x none) (x (some false)) k) :=
  test_literal false k

/-- Compare the sign of a literal with the assignment at its variable index. -/
theorem test_hit (k : Fin 3) : Tests (fun _ => False)
    (fun x : Option Bool → Tape => x none ≠ [] ∧ Hit (x none) (x (some true)) k) :=
  test_literal true k

end NeuralCodes.Cook.Cert
