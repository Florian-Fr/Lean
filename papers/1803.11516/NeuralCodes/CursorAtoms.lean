module

public import NeuralCodes.Cursor
public import NeuralCodes.StackScan

/-!
# Atomic tests for positions on a binary word

A cursor presents the suffix beginning at a position. Its length decreases as the
position increases. A parallel scan compares two such lengths, including the case of
a difference of one. A spare copy of the word tests for the first position.
-/

@[expose] public section

namespace NeuralCodes.Cook

open NeuralCodes.Stack

variable {X : Type} {C : Ctx X} {i j : (x : X) → Pos (C.word x)}

/-- Read a pair of tracks, padding the shorter one with empty symbols. -/
private theorem pair_test {S : Type} [Fintype S] {Q : X → Prop}
    (a b : ℕ) (s₀ : S) (δ : S → Option (Option Bool) → Option (Option Bool) → S)
    (P : S → Tape → Tape → Prop)
    (step : ∀ s l r, P s l r ↔ P (δ s l.head? r.head?) l.tail r.tail)
    (spec : ∀ x, P s₀ (C.track a x) (C.track b x) ↔ Q x) :
    Test C Q := by
  refine ⟨max a b + 1, ?_⟩
  intro n hn
  let u : Fin n := ⟨a, by omega⟩
  let v : Fin n := ⟨b, by omega⟩
  have h := tests_invariant s₀ (fun s t => δ s (t u) (t v))
    (fun s x => P s (x u) (x v)) (fun _ _ _ => step _ _ _)
  exact ⟨_, h.mono (fun _ h => h.elim), spec⟩

private theorem eq_length {Q : X → Prop} (a b : ℕ)
    (spec : ∀ x, (C.track a x).length = (C.track b x).length ↔ Q x) : Test C Q := by
  apply pair_test a b true (fun s u v => s && (u.isSome == v.isSome))
    (fun s l r => s = true ∧ l.length = r.length)
  · intro s l r
    cases l <;> cases r <;> simp
  simpa using spec

/-- Two cursors are at the same position. -/
theorem At.eq (hi : At C i) (hj : At C j) :
    Test C (fun x => (i x).val = (j x).val) := by
  obtain ⟨a, -, ha⟩ := hi
  obtain ⟨b, -, hb⟩ := hj
  apply eq_length a b
  intro x
  simp only [ha, hb, List.length_map, List.length_drop]
  have := (i x).isLt
  have := (j x).isLt
  omega

/-- A longer remaining suffix identifies the earlier cursor. -/
theorem At.lt (hi : At C i) (hj : At C j) :
    Test C (fun x => (i x).val < (j x).val) := by
  obtain ⟨a, -, ha⟩ := hi
  obtain ⟨b, -, hb⟩ := hj
  apply pair_test a b false (fun s u v => s || (u.isSome && v.isNone))
    (fun s l r => s = true ∨ r.length < l.length)
  · intro s l r
    cases l <;> cases r <;> simp
  intro x
  simp only [ha, hb, List.length_map, List.length_drop, Bool.false_eq_true, false_or]
  have := (i x).isLt
  have := (j x).isLt
  omega

private def nextStep : Option Bool → Option (Option Bool) → Option (Option Bool) → Option Bool
  | none, some _, some _ => none
  | none, some _, none => some true
  | some true, none, none => some true
  | _, _, _ => some false

private def nextInv : Option Bool → Tape → Tape → Prop
  | none, l, r => l.length = r.length + 1
  | some true, l, r => l = [] ∧ r = []
  | some false, _, _ => False

/-- The second cursor is immediately after the first. -/
theorem At.next (hi : At C i) (hj : At C j) :
    Test C (fun x => (i x).val + 1 = (j x).val) := by
  obtain ⟨a, -, ha⟩ := hi
  obtain ⟨b, -, hb⟩ := hj
  apply pair_test a b none nextStep nextInv
  · rintro (_ | (_ | _)) (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) <;> simp [nextInv, nextStep]
  intro x
  simp only [nextInv, ha, hb, List.length_map, List.length_drop]
  have := (i x).isLt
  have := (j x).isLt
  omega

/-- A first position has the length of an untouched copy of the word. -/
theorem At.first (hi : At C i) : Test C (fun x => (i x).val = 0) := by
  obtain ⟨a, -, ha⟩ := hi
  apply eq_length a C.used
  intro x
  simp only [ha, C.fresh _ le_rfl, List.length_map, List.length_drop]
  have := (i x).isLt
  omega

/-- The bit at a cursor, or the end marker. -/
theorem At.bit (hi : At C i) (b : Option Bool) :
    Test C (fun x => (C.word x)[(i x).val]? = b) := by
  obtain ⟨a, -, ha⟩ := hi
  let δ := fun (s : Option Bool) (u : Option (Option Bool)) (_ : Option (Option Bool)) =>
    some (s.getD (decide (u.join = b)))
  let P := fun (s : Option Bool) (l _ : Tape) => match s with
    | none => l.head?.join = b
    | some c => c = true
  apply pair_test a a none δ P
  · intro s l r
    cases s <;> simp [δ, P]
  intro x
  simp only [P, ha, List.head?_map, List.head?_drop]
  cases (C.word x)[(i x).val]? <;> rfl

/-- The last position is the cursor after the final bit, including on the empty word. -/
theorem At.last (hi : At C i) :
    Test C (fun x => (i x).val = (C.word x).length) := by
  have h := hi.bit none
  have e : (fun x => (C.word x)[(i x).val]? = none) =
      (fun x => (i x).val = (C.word x).length) := by
    funext x
    apply propext
    rw [List.getElem?_eq_none_iff]
    have := (i x).isLt
    omega
  rwa [← e]

end NeuralCodes.Cook
