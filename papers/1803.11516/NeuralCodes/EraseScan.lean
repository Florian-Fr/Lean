module

public import NeuralCodes.OrderTape
public import NeuralCodes.StackScan

/-!
# Checking a one-vertex deletion on incidence tapes

Two cursors read the rows in parallel. The length of a third suffix specifies a zero-based
column index. A one-step delay accounts for the initial marker of each row, so the first bit
read after the index cursor is exhausted is the one to clear. A column outside the row
leaves it unchanged.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

open NeuralCodes.Stack

namespace EraseScan

/-- The pending deletion is either past, due at the current bit, or due after another
one plus the number of symbols remaining on the index cursor. -/
private def clear : Option Bool → Word → List Bool → List Bool
  | none, _, xs => xs
  | some false, _, xs => xs.set 0 false
  | some true, z, xs => xs.set (z.length + 1) false

private def next : Option Bool → Option Letter → Option Bool
  | some true, z => some z.isSome
  | _, _ => none

private def value (p : Option Bool) (b : Bool) : Bool :=
  if p = some false then false else b

private theorem clear_cons (p : Option Bool) (z : Word) (a : Bool) (s : List Bool) :
    clear p z (a :: s) = value p a :: clear (next p z.head?) z.tail s := by
  rcases p with _ | (_ | _) <;> cases z <;> rfl

private def bit (a : Option Letter) : Option Bool := a.join.join.map Prod.fst

private def row (x : Word) := (bits x).map Prod.fst

private theorem row_eq (x : Word) :
    row x = match bit x.head? with
      | none => []
      | some b => b :: row x.tail := by
  rcases x with _ | ⟨(_ | (_ | p)), t⟩ <;> rfl

/-- The initial state skips the row markers. The comparison states record the pending
deletion. The final states remember the answer through the remainder of the tape. -/
private abbrev State := Option (Option Bool ⊕ Bool)

private def step : State → Option Letter → Option Letter → Option Letter → State
  | none, z, _, _ => some (.inl (some z.isSome))
  | some (.inl p), z, a, b =>
    match bit a, bit b with
    | none, none => some (.inr true)
    | some u, some v => if value p u = v then some (.inl (next p z)) else some (.inr false)
    | _, _ => some (.inr false)
  | some (.inr b), _, _, _ => some (.inr b)

private def inv : State → Word → Word → Word → Prop
  | none, z, x, y => (track false x).set z.length false = track false y
  | some (.inl p), z, x, y => clear p z (row x) = row y
  | some (.inr b), _, _, _ => b = true

private theorem advance (s : State) (z x y : Word) :
    inv s z x y ↔ inv (step s z.head? x.head? y.head?) z.tail x.tail y.tail := by
  rcases s with _ | (p | b)
  · cases z <;> rfl
  · rw [inv, row_eq x, row_eq y, step]
    cases bit x.head? with
    | none =>
      cases bit y.head? <;> rcases p with _ | (_ | _) <;> simp [inv, clear]
    | some u =>
      cases bit y.head? with
      | none => simp [clear_cons, inv]
      | some v =>
        by_cases h : value p u = v <;> simp [clear_cons, h, inv]
  · rfl

end EraseScan

/-- Test equality after deleting the column indexed by the length of the third suffix. -/
theorem tests_erase :
    Tests (fun _ : Option Bool => False) (fun x : Option Bool → Word =>
      (track false (x (some false))).set (x none).length false = track false (x (some true))) := by
  apply tests_invariant (none : EraseScan.State)
    (fun s a => EraseScan.step s (a none) (a (some false)) (a (some true)))
    (fun s x => EraseScan.inv s (x none) (x (some false)) (x (some true)))
  intro s x _
  exact EraseScan.advance s _ _ _

end NeuralCodes.OrderCert
