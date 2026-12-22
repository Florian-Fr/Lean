module

public import NeuralCodes.StackQuantifier
public import NeuralCodes.StackDriver

/-!
# Logical operations on the suffix tests for Lemma 5.17

Negation flips the return bit. Conjunction runs its second argument only after a positive
answer from the first, so the sum of the two time bounds suffices. Both operations preserve
all stacks. These operations and universal suffix quantification give the remaining logical
connectives used by the verifier.
-/

@[expose] public section

namespace NeuralCodes.Stack.Tests

variable {A S T I : Type}

private def invert (p : Program A (Keys I) S) : Program A (Keys I) S where
  start := p.start
  step s v :=
    let r := p.step s v
    (r.1.map id Bool.not, r.2)

private theorem invert_tick (p : Program A (Keys I) S) (s x) :
    (invert p).tick s x = ((p.tick s x).1.map id Bool.not, (p.tick s x).2) := rfl

private theorem invert_run {p : Program A (Keys I) S} {s x n b y} (h : p.Run s x n b y) :
    (invert p).Run s x n (!b) y := by
  induction h with
  | last he => exact .last (by rw [invert_tick, he]; rfl)
  | more he _ ih => exact .more (by rw [invert_tick, he]; rfl) ih

private def route (q : Program A (Keys I) T) : S ⊕ Bool → (S ⊕ T) ⊕ Bool
  | .inl s => .inl (.inl s)
  | .inr true => .inl (.inr q.start)
  | .inr false => .inr false

private def both (p : Program A (Keys I) S) (q : Program A (Keys I) T) :
    Program A (Keys I) (S ⊕ T) where
  start := .inl p.start
  step
    | .inl s, v =>
      let r := p.step s v
      (route q r.1, r.2)
    | .inr t, v =>
      let r := q.step t v
      (r.1.map Sum.inr id, r.2)

private theorem tick_left (p : Program A (Keys I) S) (q : Program A (Keys I) T) (s x) :
    (both p q).tick (.inl s) x = (route q (p.tick s x).1, (p.tick s x).2) := rfl

private theorem tick_right (p : Program A (Keys I) S) (q : Program A (Keys I) T) (t x) :
    (both p q).tick (.inr t) x = ((q.tick t x).1.map Sum.inr id, (q.tick t x).2) := rfl

private theorem right_run (p : Program A (Keys I) S) {q : Program A (Keys I) T} {t x n b y}
    (h : q.Run t x n b y) : (both p q).Run (.inr t) x n b y := by
  induction h with
  | last he => exact .last (by rw [tick_right, he]; rfl)
  | more he _ ih => exact .more (by rw [tick_right, he]; rfl) ih

private theorem both_run {p : Program A (Keys I) S} {q : Program A (Keys I) T} {s x n b y m c}
    (h : p.Run s x n b y) (g : q.Run q.start y m c y) :
    (both p q).Run (.inl s) x ((if b then m else 0) + n) (b && c) y := by
  induction h with
  | @last s x b y he =>
    cases b
    · exact .last (by rw [tick_left, he]; rfl)
    · exact .more (by rw [tick_left, he]; rfl) (right_run p g)
  | more he _ ih => exact .more (by rw [tick_left, he]; rfl) (ih g)

variable {R R' : I → Prop} {P Q : (I → List A) → Prop}

/-- A test remains valid under stronger empty-stack requirements. -/
theorem mono (h : Tests R P) (hr : ∀ i, R i → R' i) : Tests R' P := by
  obtain ⟨S, hS, p, t, hp⟩ := h
  exact ⟨S, hS, p, t, fun x u m hu => hp x u m fun i hi => hu i (hr i hi)⟩

/-- Transport the predicate without changing the program. -/
theorem of_iff (h : Tests R P) (he : ∀ x, P x ↔ Q x) : Tests R Q := by
  rwa [← show P = Q from funext fun x => propext (he x)]

/-- A polynomial time suffix test for negation. -/
theorem neg (h : Tests R P) : Tests R (fun x => ¬ P x) := by
  obtain ⟨S, hS, p, t, hp⟩ := h
  refine ⟨S, hS, invert p, t, fun x u m hu hx => ?_⟩
  obtain ⟨n, b, hn, hb, hr⟩ := hp x u m hu hx
  exact ⟨n, !b, hn, by simp [← hb], invert_run hr⟩

/-- A polynomial time suffix test for conjunction with short-circuit evaluation. -/
theorem conj (h : Tests R P) (g : Tests R Q) : Tests R (fun x => P x ∧ Q x) := by
  obtain ⟨S, hS, p, t, hp⟩ := h
  obtain ⟨T, hT, q, r, hq⟩ := g
  refine ⟨S ⊕ T, inferInstance, both p q, t + r, fun x u m hu hx => ?_⟩
  obtain ⟨n, b, hn, hb, hs⟩ := hp x u m hu hx
  obtain ⟨l, c, hl, hc, ht⟩ := hq x u m hu hx
  refine ⟨_, _, ?_, ?_, both_run hs ht⟩
  · rw [Polynomial.eval_add]
    split <;> omega
  · simp [hb, hc]

/-- A polynomial time suffix test for disjunction. -/
theorem disj (h : Tests R P) (g : Tests R Q) : Tests R (fun x => P x ∨ Q x) :=
  (h.neg.conj g.neg).neg.of_iff fun _ => by tauto

/-- A polynomial time suffix test for implication. -/
theorem imp (h : Tests R P) (g : Tests R Q) : Tests R (fun x => P x → Q x) :=
  (h.conj g.neg).neg.of_iff fun _ => by tauto

/-- Search all suffixes of a cursor, including the empty one. -/
theorem exSuffix [DecidableEq I] (h : Tests R P) (i : I) (hi : ¬ R i) :
    Tests (fun j => j = i ∨ R j)
      (fun x => ∃ t : List A, t <:+ x i ∧ P (Function.update x i t)) :=
  (h.neg.allSuffix i hi).neg.of_iff fun _ => by simp

/-- Initialize all cursors to the whole word and return the encoded answer in one cell. -/
theorem machine [Fintype A] [Fintype I] [DecidableEq I] (h : Tests R P)
    (bit : Bool → A) (f : List A → Bool)
    (hf : ∀ w, f w = true ↔ P (fun _ => w)) :
    ∃ T : Turing.TM2ComputableInPolyTime id id (fun w => [bit (f w)]),
      ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨S, hS, p, t, hp⟩ := h
  apply p.compile (fun k => k.2.isNone) bit f t
  intro w
  obtain ⟨n, b, hn, hb, hr⟩ :=
    hp (fun _ => w) (fun _ => []) w.length (fun _ _ => rfl) (fun _ => le_rfl)
  have he : b = f w := Bool.eq_iff_iff.mpr (hb.trans (hf w).symm)
  have hu : buf (fun _ => w) (fun _ => []) = fun k : Keys I => if k.2.isNone then w else [] := by
    funext ⟨_, k⟩
    rcases k with _ | (_ | _) <;> rfl
  rw [he, hu] at hr
  exact ⟨n, hn, hr⟩

end NeuralCodes.Stack.Tests
