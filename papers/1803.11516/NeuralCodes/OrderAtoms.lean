module

public import NeuralCodes.TableSyntax
public import NeuralCodes.StackScan

/-!
# Finite-state tests on two-track certificates

Each test scans two suffixes of the joint input and certificate tape. A row ends at the next
marker or at the end of the tape. The subset test also checks that the tracks have equal
length. The counters and comparisons stop at row boundaries, even when more rows follow.
-/

@[expose] public section

namespace NeuralCodes.OrderCert

open NeuralCodes.Stack

variable {S : Type}

/-- An invariant for a state and two unread suffixes gives a test on either choice of
cursors, including reading both tracks from a single cursor. -/
private theorem testTwo [Fintype S] (j k : Bool) (s₀ : S)
    (δ : S → Option Letter → Option Letter → S) (P : S → Word → Word → Prop)
    (step : ∀ s x y, P s x y ↔ P (δ s x.head? y.head?) x.tail y.tail) :
    Tests (fun _ => False) (fun x : Bool → Word => P s₀ (x j) (x k)) := by
  let d := fun s a b => δ s (if j then b else a) (if k then b else a)
  have run (s : S) (l r : Word) :
      P (scan d s l r) [] [] ↔ P s (if j then r else l) (if k then r else l) := by
    induction s, l, r using scan.induct d with
    | case1 => simp [scan]
    | case2 s a l ih | case3 s a l ih =>
      rw [scan, ih, step s]
      cases j <;> cases k <;> rfl
    | case4 s a l b r ih =>
      rw [scan, ih, step s]
      cases j <;> cases k <;> rfl
  have e : (fun x : Bool → Word => P (scan d s₀ (x false) (x true)) [] []) =
      (fun x : Bool → Word => P s₀ (x j) (x k)) := by
    funext x
    exact propext (by rw [run]; cases j <;> cases k <;> rfl)
  rw [← e]
  exact tests_scan d s₀ (fun s => P s [] [])

private theorem testOne [Fintype S] (j : Bool) (s₀ : S) (δ : S → Option Letter → S)
    (P : S → Word → Prop) (step : ∀ s x, P s x ↔ P (δ s x.head?) x.tail) :
    Tests (fun _ => False) (fun x : Bool → Word => P s₀ (x j)) :=
  testTwo j j s₀ (fun s a _ => δ s a) (fun s x _ => P s x) (fun s x _ => step s x)

/-- A shorter suffix starts strictly later. -/
theorem tests_length :
    Tests (fun _ => False) (fun x : Bool → Word => (x true).length < (x false).length) := by
  let δ := fun (s : Bool) (a b : Option Letter) => s || (a.isSome && b.isNone)
  let P := fun (s : Bool) (x y : Word) => s = true ∨ y.length < x.length
  have h : Tests (fun _ => False) (fun x => P false (x false) (x true)) := by
    apply testTwo false true false δ P
    intro s x y
    cases x <;> cases y <;> simp [P, δ]
  simpa [P] using h

/-- Read the first symbol to detect a pair marker. -/
theorem tests_pairRow (j : Bool) :
    Tests (fun _ => False) (fun x : Bool → Word => pairRow (x j)) := by
  let δ := fun (s : Option Bool) (a : Option Letter) =>
    some (s.getD (decide (a = some (some none))))
  let P := fun (s : Option Bool) (x : Word) => match s with
    | none => pairRow x
    | some b => b = true
  apply testOne j none δ P
  intro s x
  cases s <;> simp [P, δ, pairRow]

private def bitAt (i : Bool) : Option Letter → Option Bool
  | some (some (some p)) => some (if i then p.2 else p.1)
  | _ => none

private def body (i : Bool) (w : Word) : List Bool :=
  (bits w).map (fun p => if i then p.2 else p.1)

private theorem body_cons (i : Bool) (x : Word) :
    body i x = match bitAt i x.head? with
      | none => []
      | some b => b :: body i x.tail := by
  rcases x with _ | ⟨(_ | (_ | p)), t⟩ <;> rfl

/-- A nonempty row with a data marker. -/
theorem tests_inputRow (j : Bool) :
    Tests (fun _ => False) (fun x : Bool → Word => inputRow (x j)) := by
  let δ := fun (s : Option (Option Bool)) (a : Option Letter) => match s with
    | none => if a = some none then some none else some (some false)
    | some none => some (some (bitAt false a).isSome)
    | some (some b) => some (some b)
  let P := fun (s : Option (Option Bool)) (x : Word) => match s with
    | none => inputRow x
    | some none => bits x ≠ []
    | some (some b) => b = true
  apply testOne j none δ P
  rintro (_ | (_ | b)) x
  · by_cases h : x.head? = some none <;> simp [P, δ, h, inputRow]
  · rcases x with _ | ⟨(_ | (_ | p)), t⟩ <;> simp [P, δ, bitAt, bits]
  · rfl

/-- Initial state, then a flag for one bit seen, then a final answer on seeing either
the second bit or the row boundary. -/
private def countStep (i : Bool) :
    Option (Bool ⊕ Bool) → Option Letter → Option (Bool ⊕ Bool)
  | none, _ => some (.inl false)
  | some (.inl seen), a =>
    match bitAt i a with
    | none => some (.inr seen)
    | some false => some (.inl seen)
    | some true => if seen then some (.inr false) else some (.inl true)
  | some (.inr b), _ => some (.inr b)

private def countInv (i : Bool) : Option (Bool ⊕ Bool) → Word → Prop
  | none, x => (track i x).count true = 1
  | some (.inl seen), x => (body i x).count true + seen.toNat = 1
  | some (.inr b), _ => b = true

/-- A singleton face is represented by a track with exactly one set bit. -/
theorem tests_count (j i : Bool) :
    Tests (fun _ => False) (fun x : Bool → Word => (track i (x j)).count true = 1) := by
  apply testOne j none (countStep i) (countInv i)
  rintro (_ | (seen | b)) x
  · rfl
  · rw [countInv, body_cons, countStep]
    rcases h : bitAt i x.head? with _ | (_ | _) <;>
      cases seen <;> simp [countInv]
  · rfl

/-- Both input tracks start after the marker. When one track ends, equality of widths
requires that the other has ended too. -/
private def subStep (i l : Bool) :
    Option (Option Bool) → Option Letter → Option Letter → Option (Option Bool)
  | none, _, _ => some none
  | some none, a, b =>
    match bitAt i a, bitAt l b with
    | none, none => some (some true)
    | some x, some y => if x = true → y = true then some none else some (some false)
    | _, _ => some (some false)
  | some (some b), _, _ => some (some b)

private def subInv (i l : Bool) : Option (Option Bool) → Word → Word → Prop
  | none, x, y => subBits (track i x) (track l y)
  | some none, x, y => subBits (body i x) (body l y)
  | some (some b), _, _ => b = true

/-- Compare the selected tracks for equal width and coordinatewise inclusion. -/
theorem tests_subBits (j k i l : Bool) :
    Tests (fun _ => False) (fun x : Bool → Word => subBits (track i (x j)) (track l (x k))) := by
  apply testTwo j k none (subStep i l) (subInv i l)
  rintro (_ | (_ | b)) x y
  · rfl
  · rw [subInv, body_cons i, body_cons l, subStep]
    rcases bitAt i x.head? with _ | (_ | _) <;>
      rcases bitAt l y.head? with _ | (_ | _) <;> simp [subInv, subBits]
  · rfl

theorem tests_marker (j : Bool) :
    Tests (fun _ => False) (fun x : Bool → Word => (x j).head? = some none) := by
  let δ := fun (s : Option Bool) (a : Option Letter) => some (s.getD (decide (a = some none)))
  let P := fun (s : Option Bool) (x : Word) => match s with
    | none => x.head? = some none
    | some b => b = true
  apply testOne j none δ P
  intro s x
  cases s <;> simp [P, δ]

theorem tests_boundary (j : Bool) :
    Tests (fun _ => False) (fun x : Bool → Word => boundary (x j)) := by
  let δ := fun (s : Option (Option Bool)) (a : Option Letter) => match s with
    | none => if a = some none then some none else some (some false)
    | some none => some (some (decide (a = some (some none))))
    | some (some b) => some (some b)
  let P := fun (s : Option (Option Bool)) (x : Word) => match s with
    | none => boundary x
    | some none => x.head? = some (some none)
    | some (some b) => b = true
  apply testOne j none δ P
  rintro (_ | (_ | b)) x
  · by_cases h : x.head? = some none <;> simp [P, δ, h, boundary]
  · simp [P, δ]
  · rfl

/-- Every input row must give a nonempty face. -/
theorem tests_active (j : Bool) :
    Tests (fun _ => False) (fun x : Bool → Word => true ∈ track false (x j)) := by
  let δ := fun (s : Option (Option Bool)) (a : Option Letter) => match s with
    | none => some none
    | some none => match bitAt false a with
      | none => some (some false)
      | some true => some (some true)
      | some false => some none
    | some (some b) => some (some b)
  let P := fun (s : Option (Option Bool)) (x : Word) => match s with
    | none => true ∈ track false x
    | some none => true ∈ body false x
    | some (some b) => b = true
  apply testOne j none δ P
  rintro (_ | (_ | b)) x
  · rfl
  · change true ∈ body false x ↔ _
    rw [body_cons]
    rcases h : bitAt false x.head? with _ | (_ | _) <;> simp [δ, h, P]
  · rfl

/-- Compare row widths by checking for simultaneous delimiters. -/
theorem tests_width :
    Tests (fun _ => False) (fun x : Bool → Word =>
      (track false (x false)).length = (track false (x true)).length) := by
  let δ := fun (s : Option (Option Bool)) (a b : Option Letter) => match s with
    | none => some none
    | some none =>
      match bitAt false a, bitAt false b with
      | none, none => some (some true)
      | some _, some _ => some none
      | _, _ => some (some false)
    | some (some b) => some (some b)
  let P := fun (s : Option (Option Bool)) (x y : Word) => match s with
    | none => (track false x).length = (track false y).length
    | some none => (body false x).length = (body false y).length
    | some (some b) => b = true
  apply testTwo false true none δ P
  rintro (_ | (_ | b)) x y
  · rfl
  · change (body false x).length = (body false y).length ↔ _
    rw [body_cons, body_cons false y]
    cases hx : bitAt false x.head? <;> cases hy : bitAt false y.head? <;> simp [δ, hx, hy, P]
  · rfl

end NeuralCodes.OrderCert
