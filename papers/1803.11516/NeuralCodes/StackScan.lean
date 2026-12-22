module

public import NeuralCodes.StackTest

/-!
# Synchronous scans of finitely many suffixes

A finite-state scan reads the suffixes in parallel, padding shorter ones with
`none`. At each step the machine puts the symbols it reads onto auxiliary stacks.
Reversing these transfers restores the suffixes, so nested tests can use the
same auxiliary stacks.
-/

@[expose] public section

namespace NeuralCodes.Stack

variable {A S I : Type}

namespace Scan

private def memory (x p u : I → List A) : Keys I → List A
  | (i, none) => x i
  | (i, some false) => p i
  | (i, some true) => u i

private def pushHead : Option A → Op A
  | some a => .push a
  | none => .stay

private def takeStep (r : Keys I → Option A) : Keys I → Op A
  | (_, none) => .pop
  | (i, some false) => pushHead (r (i, none))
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

variable [Fintype I] (δ : S → (I → Option A) → S) (s₀ : S) (accept : S → Bool)

/-- The left summand of the state space performs the scan. The right summand
restores the input while retaining the final state of the scan. -/
private def program : Program A (Keys I) (S ⊕ S) where
  start := .inl s₀
  step
    | .inl s, r =>
      if ∀ i, (r (i, none)).isNone then (.inl (.inr s), fun _ => .stay)
      else (.inl (.inl (δ s fun i => r (i, none))), takeStep r)
    | .inr s, r =>
      if ∀ i, (r (i, some false)).isNone then (.inr (accept s), fun _ => .stay)
      else (.inl (.inr s), giveStep r)

private theorem give_tick (s : S) (x p u : I → List A) (hne : ∃ i, p i ≠ []) :
    (program δ s₀ accept).tick (.inr s) (memory x p u) =
      (.inl (.inr s), memory (fun i => carry (p i) (x i)) (fun i => (p i).tail) u) := by
  simp only [Program.tick, program, memory, ite_eq_right (active hne)]
  refine Prod.ext rfl (funext ?_)
  rintro ⟨i, _ | (_ | _)⟩
  · simp only [giveStep, memory]
    cases p i <;> rfl
  · rfl
  · rfl

private theorem take_tick (s : S) (x p u : I → List A) (hne : ∃ i, x i ≠ []) :
    (program δ s₀ accept).tick (.inl s) (memory x p u) =
      (.inl (.inl (δ s fun i => (x i).head?)),
        memory (fun i => (x i).tail) (fun i => carry (x i) (p i)) u) := by
  simp only [Program.tick, program, memory, ite_eq_right (active hne)]
  refine Prod.ext rfl (funext ?_)
  rintro ⟨i, _ | (_ | _)⟩
  · rfl
  · simp only [takeStep, memory]
    cases x i <;> rfl
  · rfl

omit [Fintype I] in
private theorem decr {k : ℕ} {x : I → List A}
    (hx : ∀ i, (x i).length ≤ k) (h : ∃ i, x i ≠ []) : k - 1 < k := by
  obtain ⟨i, hi⟩ := h
  have := hx i
  have := List.length_pos_of_ne_nil hi
  omega

private theorem restore (s : S) (u : I → List A) (m : ℕ) (x p : I → List A)
    (hp : ∀ i, (p i).length ≤ m) :
    ∃ n ≤ m + 1, (program δ s₀ accept).Run (.inr s) (memory x p u) n (accept s)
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

private theorem read (P : S → (I → List A) → Prop)
    (ha : ∀ s, accept s = true ↔ P s (fun _ => []))
    (step : ∀ s x, (∃ i, x i ≠ []) →
      (P s x ↔ P (δ s (fun i => (x i).head?)) (fun i => (x i).tail)))
    (u : I → List A) (m k : ℕ) (s : S) (x p : I → List A)
    (hx : ∀ i, (x i).length ≤ k) (hp : ∀ i, (p i).length + (x i).length ≤ m) :
    ∃ n b, n ≤ k + m + 2 ∧ (b = true ↔ P s x) ∧
      (program δ s₀ accept).Run (.inl s) (memory x p u) n b
        (memory (fun i => (p i).reverse ++ x i) (fun _ => []) u) := by
  induction k using Nat.strong_induction_on generalizing s x p with
  | ind k ih =>
    by_cases he : ∃ i, x i ≠ []
    · have hk := decr hx he
      obtain ⟨n, b, hn, hb, hr⟩ := ih (k - 1) hk (δ s (fun i => (x i).head?))
        (fun i => (x i).tail) (fun i => carry (x i) (p i))
        (fun i => by rw [List.length_tail]; exact Nat.sub_le_sub_right (hx i) _)
        (fun i => by rw [carry_size]; exact hp i)
      simp only [carry_reverse] at hr
      exact ⟨n + 1, b, by omega, hb.trans (step _ _ he).symm,
        .more (take_tick δ s₀ accept s x p u he) hr⟩
    push Not at he
    have : x = fun _ => [] := funext he
    subst x
    obtain ⟨n, hn, hr⟩ := restore δ s₀ accept s u m (fun _ => []) p (by simpa using hp)
    refine ⟨n + 1, accept s, by omega, ha s, .more ?_ hr⟩
    simp [Program.tick, program, memory, Op.act]
    rfl

omit [Fintype I] in
private theorem memory_eq (x u : I → List A) : memory x (fun _ => []) u = buf x u := by
  funext i
  rcases i with ⟨_, _ | (_ | _)⟩ <;> rfl

end Scan

open Scan

/-- Tests by parallel scans. A property maintained on every nonempty step of the
scan is decided by testing the property at its finite final state with all cursors
exhausted. The scan and restoration together take at most `2m + 2` steps. -/
theorem tests_invariant {I A S : Type} [Fintype I] [DecidableEq I] [Fintype S] (s₀ : S)
    (δ : S → (I → Option A) → S) (P : S → (I → List A) → Prop)
    (step : ∀ s x, (∃ i, x i ≠ []) →
      (P s x ↔ P (δ s (fun i => (x i).head?)) (fun i => (x i).tail))) :
    Tests (fun _ : I => False) (P s₀) := by
  classical
  refine ⟨S ⊕ S, inferInstance, program δ s₀ (fun t => decide (P t (fun _ => []))),
    Polynomial.X + Polynomial.X + Polynomial.C 2, ?_⟩
  intro x u m _ hm
  obtain ⟨n, b, hn, hb, hr⟩ := read δ s₀ (fun t => decide (P t (fun _ => []))) P
    (fun _ => decide_eq_true_iff) step u m m s₀ x (fun _ => []) hm (by simpa using hm)
  simp only [List.reverse_nil, List.nil_append, memory_eq] at hr
  refine ⟨n, b, ?_, hb, hr⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using hn

/-- A synchronous padded scan of two suffixes in a finite state space is a polynomial test. -/
theorem tests_scan [Fintype S] (δ : S → Option A → Option A → S) (s : S) (acc : S → Prop) :
    Tests (fun _ => False) (fun x => acc (scan δ s (x false) (x true))) := by
  refine tests_invariant s (fun t r => δ t (r false) (r true))
    (fun t x => acc (scan δ t (x false) (x true))) ?_
  intro t x hx
  change acc (scan δ t (x false) (x true)) ↔
    acc (scan δ (δ t (x false).head? (x true).head?) (x false).tail (x true).tail)
  cases hf : x false <;> cases ht : x true
  · obtain ⟨i, hi⟩ := hx
    cases i
    · contradiction
    · contradiction
  all_goals rw [scan]; rfl

end NeuralCodes.Stack
