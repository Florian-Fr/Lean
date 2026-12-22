module

public import NeuralCodes.SatTest
public import NeuralCodes.StackScan
public import NeuralCodes.StackLogic

/-!
# Checking the block layout of a certificate

A right fold with finitely many possible values admits a scan from the left. The state
records the acceptance test on the value of the remaining suffix. This checks the last
bit of the data, the number of zeros modulo three and the positions of clause starts.
-/

@[expose] public section

namespace NeuralCodes.Cook.Cert

open Stack

/-- Precompose the acceptance predicate with the transition for each symbol read. -/
private theorem scan_right {S : Type} [Fintype S] (i : Option Bool) (f : Tape → S)
    (step : Option Bool → S → S) (h : ∀ a l, f (a :: l) = step a (f l))
    (accept : S → Prop) :
    Tests (fun _ => False) (fun x : Option Bool → Tape => accept (f (x i))) := by
  classical
  let update := fun (s : S → Bool) (r : Option Bool → Option (Option Bool)) =>
    match r i with
    | none => s
    | some a => s ∘ step a
  have ht := tests_invariant (fun y => decide (accept y)) update
    (fun s x => s (f (x i)) = true) (by
      intro s x _
      dsimp only [update]
      cases x i with
      | nil => rfl
      | cons a l => rw [h]; rfl)
  exact ht.of_iff (fun _ => decide_eq_true_iff)

/-- The last bit before the delimiter and the residue of the number of blocks. -/
theorem test_shape :
    Tests (fun _ => False) (fun x : Option Bool → Tape => Shape (x (some false))) := by
  have hend := scan_right (some false) (fun s => (data s).getLast?)
    (fun a z => match a with
      | none => none
      | some b => some (z.getD (some b)))
    (by rintro (_ | b) l <;> simp [data, List.getLast?_cons])
    (fun z => z = some (some false))
  have hmod := scan_right (some false) (fun s => Fin.ofNat 3 (zeros s))
    (fun a r => match a with
      | none => 0
      | some true => r
      | some false => r + 1)
    (by rintro (_ | (_ | _)) l <;> simp [zeros, data, Fin.ext_iff, Fin.add_def])
    (fun r => r.val = 1)
  exact (hend.conj hmod).of_iff (fun x => by simp [Shape])

/-- Summarize both the current zero count and the clause-start condition at the head. -/
private def profile (s : Tape) : (Bool × Fin 3) × Bool :=
  ((decide (0 < zeros s), Fin.ofNat 3 (zeros s)), decide (s.head? = some (some false) ∧
    0 < zeros s.tail ∧ zeros s.tail % 3 = 0))

private def extend : Option Bool → (Bool × Fin 3) × Bool → (Bool × Fin 3) × Bool
  | none, _ => ((false, 0), false)
  | some true, (z, _) => (z, false)
  | some false, ((p, r), _) => ((true, r + 1), p && decide (r.val = 0))

private theorem profile_cons (a : Option Bool) (s : Tape) :
    profile (a :: s) = extend a (profile s) := by
  rcases a with _ | (_ | _) <;>
    simp [profile, extend, zeros, data, Fin.ext_iff, Fin.add_def]

/-- The suffix starts just before a nonzero multiple of three literal blocks and
contains the delimiter. -/
theorem test_start :
    Tests (fun _ => False) (fun x : Option Bool → Tape => Start (x none)) := by
  have hp := scan_right none profile extend profile_cons (fun z => z.2 = true)
  have hm := scan_right none (fun s => decide (none ∈ s))
    (fun a b => a.isNone || b) (by rintro (_ | a) l <;> simp) (fun z => z = true)
  exact (hp.conj hm).of_iff (fun x => by simp [profile, Start, and_assoc])

/-- The assignment begins immediately after the marker. -/
theorem test_mark :
    Tests (fun _ => False) (fun x : Option Bool → Tape => Mark (x (some true))) :=
  scan_right (some true) List.head? (fun a _ => some a) (fun _ _ => rfl)
    (fun z => z = some none)

end NeuralCodes.Cook.Cert
