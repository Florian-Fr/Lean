module

public import NeuralCodes.LinkView
public import NeuralCodes.StackScan
public import NeuralCodes.CursorMove

/-!
# Scanning projected link rows

Each view has a finite set of states. In the masked view a state is a suffix of
the fixed mask, and an input one consumes one mask bit. Other views depend only
on the current symbol. A scan of two views therefore checks relations on the
projected rows without storing those rows.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open Stack OrderCert

private def maskBits : View → List Bool
  | .mask b => b
  | _ => []

private abbrev State (a : View) := {m : List Bool // m ∈ (maskBits a).tails}

private def init (a : View) : State a := ⟨maskBits a, by simp⟩

private def body (a : View) (m : State a) (l : Word) : List Bool :=
  let t := bits l
  match a with
  | .original => t.map Prod.fst
  | .mask _ => select m.val (t.map Prod.fst)
  | .tag => key (t.map Prod.fst, t.map Prod.snd)
  | .lower => (clean (t.map Prod.fst, t.map Prod.snd)).1
  | .upper => t.map Prod.snd

private theorem read_eq (a : View) (x : Word) :
    read a x = body a (init a) x.tail := by
  cases a <;> rfl

private def next {a : View} (m : State a) : Option Letter → State a
  | some (some (some (true, _))) =>
    ⟨m.val.tail, (List.mem_tails _ _).mpr ((List.tail_suffix _).trans
      ((List.mem_tails _ _).mp m.property))⟩
  | _ => m

private def emit (a : View) (m : State a) : Option Letter → Option Bool
  | some (some (some (p, q))) => some (match a with
    | .original => p
    | .mask _ => p && m.val.headD false
    | .tag => p && !q
    | .lower => p && q
    | .upper => q)
  | _ => none

private theorem body_eq (a : View) (m : State a) (x : Word) :
    body a m x =
      match emit a m x.head? with
      | none => []
      | some p => p :: body a (next m x.head?) x.tail := by
  rcases x with _ | ⟨(_ | (_ | ⟨(_ | _), _⟩)), _⟩ <;> cases a <;> rfl

private def compareBits (want : Bool) : List Bool → List Bool → Prop :=
  if want then subBits else apart

private abbrev PairState (a b : View) := Option ((State a × State b) ⊕ Bool)

private def pairStep (a b : View) (want : Bool) :
    PairState a b → Option Letter → Option Letter → PairState a b
  | none, _, _ => some (.inl (init a, init b))
  | some (.inr h), _, _ => some (.inr h)
  | some (.inl (m, n)), x, y =>
    match emit a m x, emit b n y with
    | none, none => some (.inr true)
    | some p, some q =>
      if p = true → q = want then some (.inl (next m x, next n y))
      else some (.inr false)
    | _, _ => some (.inr false)

private def pairInv (a b : View) (want : Bool) : PairState a b → Word → Word → Prop
  | none, x, y => compareBits want (read a x) (read b y)
  | some (.inr h), _, _ => h = true
  | some (.inl (m, n)), x, y => compareBits want (body a m x) (body b n y)

private theorem pair_spec (a b : View) (want : Bool) (s : PairState a b) (x y : Word) :
    pairInv a b want s x y ↔
      pairInv a b want (pairStep a b want s x.head? y.head?) x.tail y.tail := by
  rcases s with _ | (⟨m, n⟩ | h)
  · simp only [pairInv, pairStep, read_eq]
  · rw [pairInv, body_eq a, body_eq b n y, pairStep]
    cases want <;>
      rcases emit a m x.head? with _ | (_ | _) <;>
      rcases emit b n y.head? with _ | (_ | _) <;>
      simp [pairInv, compareBits, subBits, apart]
  · rfl

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem pair_test (i j : I) (a b : View) (want : Bool) :
    Tests (fun _ => False) (fun x : I → Word => compareBits want (read a (x i)) (read b (x j))) :=
  tests_invariant (none : PairState a b) (fun s h => pairStep a b want s (h i) (h j))
    (fun s x => pairInv a b want s (x i) (x j)) (fun s x _ => pair_spec a b want s (x i) (x j))

/-- Inclusion of two projected rows of equal width. -/
theorem test_sub (i j : I) (a b : View) :
    Tests (fun _ => False) (fun x : I → Word => subBits (read a (x i)) (read b (x j))) :=
  pair_test i j a b true

/-- Disjointness of two projected rows of equal width. -/
theorem test_apart (i j : I) (a b : View) :
    Tests (fun _ => False) (fun x : I → Word => apart (read a (x i)) (read b (x j))) :=
  pair_test i j a b false

/-- Equality of any two projections. -/
theorem test_eq (i j : I) (a b : View) :
    Tests (fun _ => False) (fun x : I → Word => read a (x i) = read b (x j)) :=
  ((test_sub i j a b).conj (test_sub j i b a)).of_iff (fun _ => subBits_antisymm _ _)

private abbrev CountState (a : View) := Option ((State a × Bool) ⊕ Bool)

private def countStep (a : View) (exactly : Bool) :
    CountState a → Option Letter → CountState a
  | none, _ => some (.inl (init a, false))
  | some (.inr h), _ => some (.inr h)
  | some (.inl (m, seen)), x =>
    match emit a m x with
    | none => some (.inr seen)
    | some false => some (.inl (next m x, seen))
    | some true =>
      if !exactly then some (.inr true)
      else if seen then some (.inr false)
      else some (.inl (next m x, true))

private def counts (exactly seen : Bool) (l : List Bool) : Prop :=
  if exactly then l.count true + seen.toNat = 1 else seen = true ∨ true ∈ l

private def countInv (a : View) (exactly : Bool) : CountState a → Word → Prop
  | none, x => counts exactly false (read a x)
  | some (.inr h), _ => h = true
  | some (.inl (m, seen)), x => counts exactly seen (body a m x)

private theorem count_spec (a : View) (exactly : Bool) (s : CountState a) (x : Word) :
    countInv a exactly s x ↔ countInv a exactly (countStep a exactly s x.head?) x.tail := by
  rcases s with _ | (⟨m, seen⟩ | h)
  · simp only [countInv, countStep, read_eq]
  · rw [countInv, body_eq a, countStep]
    rcases emit a m x.head? with _ | (_ | _) <;> cases seen <;> cases exactly <;>
      simp [countInv, counts]
  · rfl

private theorem count_test (i : I) (a : View) (exactly : Bool) :
    Tests (fun _ => False) (fun x : I → Word => counts exactly false (read a (x i))) :=
  tests_invariant (none : CountState a) (fun s h => countStep a exactly s (h i))
    (fun s x => countInv a exactly s (x i)) (fun s x _ => count_spec a exactly s (x i))

/-- At least one selected bit occurs. -/
theorem test_true (i : I) (a : View) :
    Tests (fun _ => False) (fun x : I → Word => true ∈ read a (x i)) :=
  (count_test i a false).of_iff (fun _ => by simp [counts])

/-- Exactly one selected bit occurs. -/
theorem test_one (i : I) (a : View) :
    Tests (fun _ => False) (fun x : I → Word => (read a (x i)).count true = 1) :=
  count_test i a true

end NeuralCodes.LinkCert
