module

public import NeuralCodes.Drive

/-!
# Scanning several suffixes at independent speeds

The main cursor moves once per step. The finite controller chooses the other cursors
that move on each step, using all the current heads. Each cursor records the prefix it
has consumed in a private stack. A parallel transfer restores the input to each cursor.
-/

@[expose] public section

namespace NeuralCodes.Stack

variable {A S I : Type}

namespace Driven

private def memory (x p u : I → List A) : Keys I → List A
  | (i, none) => x i
  | (i, some false) => p i
  | (i, some true) => u i

private def pushHead : Option A → Op A
  | some a => .push a
  | none => .stay

private def takeStep (move : I → Bool) (r : Keys I → Option A) : Keys I → Op A
  | (i, none) => if move i then .pop else .stay
  | (i, some false) => if move i then pushHead (r (i, none)) else .stay
  | (_, some true) => .stay

private def giveStep (r : Keys I → Option A) : Keys I → Op A
  | (i, none) => pushHead (r (i, some false))
  | (_, some false) => .pop
  | (_, some true) => .stay

private def carry : List A → List A → List A
  | [], p => p
  | a :: _, p => a :: p

private theorem carry_reverse (x p : List A) :
    (carry x p).reverse ++ x.tail = p.reverse ++ x := by
  cases x <;> simp [carry]

private theorem carry_size (x p : List A) :
    (carry x p).length + x.tail.length = p.length + x.length := by
  cases x <;> simp [carry]; omega

private theorem tail_reverse (p x : List A) :
    p.tail.reverse ++ carry p x = p.reverse ++ x := by
  cases p <;> simp [carry]

private theorem active {x : I → List A} (h : ∃ i, x i ≠ []) :
    ¬ ∀ i, (x i).head?.isNone = true := by
  obtain ⟨i, hi⟩ := h
  intro he
  exact hi (by simpa using he i)

private def move (b : I → Bool) : Option I → Bool
  | none => true
  | some i => b i

private def cut (b : I → Bool) (x : I → List A) (i : I) : List A :=
  if b i then (x i).tail else x i

private def save (b : I → Bool) (x p : I → List A) (i : I) : List A :=
  if b i then carry (x i) (p i) else p i

private theorem keep_size (b : I → Bool) (x p : I → List A) (i : I) :
    (save b x p i).length + (cut b x i).length = (p i).length + (x i).length := by
  unfold save cut
  split
  · exact carry_size _ _
  rfl

private theorem keep (b : I → Bool) (x p : I → List A) (i : I) :
    (save b x p i).reverse ++ cut b x i = (p i).reverse ++ x i := by
  unfold save cut
  split
  · exact carry_reverse _ _
  rfl

variable [Fintype I] (δ : S → A → (I → Option A) → S × (I → Bool))
  (s₀ : S) (accept : S → (I → Option A) → Bool)

private def program : Program A (Keys (Option I)) (S ⊕ Bool) where
  start := .inl s₀
  step
    | .inl s, r =>
      match r (none, none) with
      | none => (.inl (.inr (accept s fun i => r (some i, none))), fun _ => .stay)
      | some a =>
        let t := δ s a (fun i => r (some i, none))
        (.inl (.inl t.1), takeStep (move t.2) r)
    | .inr s, r =>
      if ∀ i, (r (i, some false)).isNone then (.inr s, fun _ => .stay)
      else (.inl (.inr s), giveStep r)

private theorem give_tick (s : Bool) (x p u : Option I → List A) (hne : ∃ i, p i ≠ []) :
    (program δ s₀ accept).tick (.inr s) (memory x p u) =
      (.inl (.inr s), memory (fun i => carry (p i) (x i)) (fun i => (p i).tail) u) := by
  simp only [Program.tick, program, memory, ite_eq_right (active hne)]
  refine Prod.ext rfl (funext ?_)
  rintro ⟨i, _ | (_ | _)⟩
  · simp only [giveStep, memory]
    cases p i <;> rfl
  · rfl
  · rfl

private theorem take_tick (s : S) (x p u : Option I → List A) {a : A} {l : List A}
    (hl : x none = a :: l) :
    let t := δ s a (fun i => (x (some i)).head?)
    (program δ s₀ accept).tick (.inl s) (memory x p u) =
      (.inl (.inl t.1), memory (cut (move t.2) x) (save (move t.2) x p) u) := by
  simp only [Program.tick, program, memory, hl, List.head?_cons]
  refine Prod.ext rfl (funext ?_)
  rintro ⟨i, _ | (_ | _)⟩
  · simp only [takeStep, memory, cut]
    split <;> rfl
  · simp only [takeStep, memory, save]
    split
    · cases x i <;> rfl
    rfl
  rfl

omit [Fintype I] in
private theorem decr {k : ℕ} {x : Option I → List A}
    (hx : ∀ i, (x i).length ≤ k) (h : ∃ i, x i ≠ []) : k - 1 < k := by
  obtain ⟨i, hi⟩ := h
  have := hx i
  have := List.length_pos_of_ne_nil hi
  omega

private theorem restore (s : Bool) (u : Option I → List A) (m : ℕ) (x p : Option I → List A)
    (hp : ∀ i, (p i).length ≤ m) :
    ∃ n ≤ m + 1, (program δ s₀ accept).Run (.inr s) (memory x p u) n s
      (memory (fun i => (p i).reverse ++ x i) (fun _ => []) u) := by
  induction m using Nat.strong_induction_on generalizing x p with
  | ind m ih =>
    by_cases he : ∃ i, p i ≠ []
    · have hm := decr hp he
      obtain ⟨n, hn, hr⟩ := ih (m - 1) hm (fun i => carry (p i) (x i)) (fun i => (p i).tail)
        (fun i => by rw [List.length_tail]; exact Nat.sub_le_sub_right (hp i) _)
      simp only [tail_reverse] at hr
      exact ⟨n + 1, by omega, .more (give_tick δ s₀ accept s x p u he) hr⟩
    push Not at he
    have : p = fun _ => [] := funext he
    subst p
    refine ⟨1, by omega, .last ?_⟩
    simp [Program.tick, program, memory, Op.act]
    rfl

private theorem read (P : S → List A → (I → List A) → Prop)
    (base : ∀ a ys, P a [] ys ↔ accept a (fun i => (ys i).head?) = true)
    (step : ∀ a b l ys, P a (b :: l) ys ↔ let t := δ a b (fun i => (ys i).head?)
      P t.1 l (fun i => if t.2 i then (ys i).tail else ys i))
    (u : Option I → List A) (m : ℕ) (s : S) (l : List A)
    (x p : Option I → List A) (hl : x none = l)
    (hp : ∀ i, (p i).length + (x i).length ≤ m) :
    ∃ n b, n ≤ l.length + m + 2 ∧ (b = true ↔ P s l (fun i => x (some i))) ∧
      (program δ s₀ accept).Run (.inl s) (memory x p u) n b
        (memory (fun i => (p i).reverse ++ x i) (fun _ => []) u) := by
  induction l generalizing s x p with
  | nil =>
    obtain ⟨n, hn, hr⟩ := restore δ s₀ accept (accept s fun i => (x (some i)).head?)
      u m x p (fun i => (Nat.le_add_right _ _).trans (hp i))
    refine ⟨n + 1, _, by omega, (base _ _).symm, .more ?_ hr⟩
    simp [Program.tick, program, memory, hl, Op.act]
    rfl
  | cons a l ih =>
    let t := δ s a (fun i => (x (some i)).head?)
    obtain ⟨n, b, hn, hb, hr⟩ := ih t.1 (cut (move t.2) x) (save (move t.2) x p)
      (by simp [cut, move, hl]) (fun i => by rw [keep_size]; exact hp i)
    simp only [keep] at hr
    rw [step]
    exact ⟨n + 1, b, by rw [List.length_cons]; omega, hb,
      .more (take_tick δ s₀ accept s x p u hl) hr⟩

omit [Fintype I] in
private theorem memory_eq (x u : I → List A) : memory x (fun _ => []) u = buf x u := by
  funext i
  rcases i with ⟨_, _ | (_ | _)⟩ <;> rfl

end Driven

open Driven

/-- A test with a driving cursor and independently advancing auxiliary cursors.
The controller may inspect the other heads when the main cursor runs out. The scan
and restoration together take at most twice the maximum length plus two steps. -/
theorem tests_drive_invariant [Fintype S] [Fintype I] [DecidableEq I]
    (δ : S → A → (I → Option A) → S × (I → Bool)) (s : S)
    (P : S → List A → (I → List A) → Prop) (acc : S → (I → Option A) → Prop)
    (base : ∀ a ys, P a [] ys ↔ acc a (fun i => (ys i).head?))
    (step : ∀ a b l ys, P a (b :: l) ys ↔ let t := δ a b (fun i => (ys i).head?)
      P t.1 l (fun i => if t.2 i then (ys i).tail else ys i)) :
    Tests (fun _ => False)
      (fun x : Option I → List A => P s (x none) (fun i => x (some i))) := by
  classical
  let f := fun t r => decide (acc t r)
  refine ⟨S ⊕ Bool, inferInstance, program δ s f,
    Polynomial.X + Polynomial.X + Polynomial.C 2, ?_⟩
  intro x u m _ hm
  obtain ⟨n, b, hn, hb, hr⟩ := read δ s f P (by simpa [f] using base) step u m s
    (x none) x (fun _ => []) rfl (by simpa using hm)
  simp only [List.reverse_nil, List.nil_append, memory_eq] at hr
  refine ⟨n, b, ?_, hb, hr⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have := hm none
  omega

/-- A finite controller may also accept using just its final state. -/
theorem tests_drive [Fintype S] [Fintype I] [DecidableEq I]
    (δ : S → A → (I → Option A) → S × (I → Bool)) (s : S) (acc : S → Prop) :
    Tests (fun _ => False)
      (fun x : Option I → List A => acc (drive δ s (x none) (fun i => x (some i)))) :=
  tests_drive_invariant δ s (fun t l ys => acc (drive δ t l ys)) (fun t _ => acc t)
    (fun _ _ => Iff.rfl) (fun _ _ _ _ => by rw [drive])

end NeuralCodes.Stack
