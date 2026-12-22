module

public import NeuralCodes.StackTest

/-!
# Quantifying over suffixes of an incidence tape

The verifier of Lemma 5.17 runs a test on each suffix of one tape, moving the prefix to
a spare stack. The inner test leaves the stacks as it found them. A negative answer or
exhaustion of all suffixes starts a backward traversal that restores the tape.
-/

@[expose] public section

namespace NeuralCodes.Stack

open Function

namespace Quantifier

variable {A S I : Type} [DecidableEq I] (P : Program A (Keys I) S) (i : I)

/-- The three phases are the inner program, an advance to the next suffix and a rewind
carrying a return value. -/
private def loop : Program A (Keys I) (S ⊕ Option Bool) where
  start := .inl P.start
  step
    | .inl s, v =>
      let t := P.step s v
      (.inl (t.1.elim Sum.inl (fun b => .inr (if b then none else some false))), t.2)
    | .inr none, v =>
      match v (i, none) with
      | some a => (.inl (.inl P.start), fun k =>
          if k = (i, none) then .pop else if k = (i, some true) then .push a else .stay)
      | none => (.inl (.inr (some true)), fun _ => .stay)
    | .inr (some b), v =>
      match v (i, some true) with
      | some a => (.inl (.inr (some b)), fun k =>
          if k = (i, some true) then .pop else if k = (i, none) then .push a else .stay)
      | none => (.inr b, fun _ => .stay)

private theorem tick_inner (s : S) (x : Keys I → List A) :
    (loop P i).tick (.inl s) x =
      (.inl ((P.tick s x).1.elim Sum.inl
        (fun b => .inr (if b then none else some false))), (P.tick s x).2) := rfl

private theorem inner {s x n b y m c z} (h : P.Run s x n b y)
    (hr : (loop P i).Run (.inr (if b then none else some false)) y m c z) :
    (loop P i).Run (.inl s) x (m + n) c z := by
  induction h with
  | last he => exact .more (by rw [tick_inner, he]; rfl) hr
  | more he _ ih => exact .more (by rw [tick_inner, he]; rfl) (ih hr)

variable (x u : I → List A)

private def atSuffix (l r : List A) : Keys I → List A := buf (update x i l) (update u i r)

private theorem advance (a : A) (l r : List A) :
    (loop P i).tick (.inr none) (atSuffix i x u (a :: l) r) =
      (.inl (.inl P.start), atSuffix i x u l (a :: r)) := by
  simp only [Program.tick, loop, atSuffix, buf, update_self, List.head?_cons]
  congr 1
  funext ⟨j, k⟩
  by_cases h : j = i
  · subst j
    rcases k with _ | (_ | _) <;> simp [Op.act, buf]
  · rcases k with _ | (_ | _) <;> simp [Op.act, buf, h]

private theorem back (a : A) (l r : List A) (b : Bool) :
    (loop P i).tick (.inr (some b)) (atSuffix i x u l (a :: r)) =
      (.inl (.inr (some b)), atSuffix i x u (a :: l) r) := by
  simp only [Program.tick, loop, atSuffix, buf, update_self, List.head?_cons]
  congr 1
  funext ⟨j, k⟩
  by_cases h : j = i
  · subst j
    rcases k with _ | (_ | _) <;> simp [Op.act, buf]
  · rcases k with _ | (_ | _) <;> simp [Op.act, buf, h]

private theorem rewind (l r : List A) (b : Bool) :
    (loop P i).Run (.inr (some b)) (atSuffix i x u l r) (r.length + 1) b
      (atSuffix i x u (r.reverse ++ l) []) := by
  induction r generalizing l with
  | nil =>
    apply Program.Run.last
    simp [Program.tick, loop, atSuffix, buf, Op.act]
    rfl
  | cons a r ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .more (back P i x u a l r b) (ih _)

private theorem exhausted (r : List A) :
    (loop P i).Run (.inr none) (atSuffix i x u [] r) (r.length + 2) true
      (atSuffix i x u (r.reverse ++ []) []) := by
  refine .more ?_ (rewind P i x u [] r true)
  simp [Program.tick, loop, atSuffix, buf, Op.act]
  rfl

private theorem loop_run {Q : (I → List A) → Prop} (d : ℕ) (l r : List A)
    (h : ∀ t : List A, t <:+ l → ∀ v, ∃ n b, n ≤ d ∧ (b = true ↔ Q (update x i t)) ∧
      P.Run P.start (atSuffix i x u t v) n b (atSuffix i x u t v)) :
    ∃ n b, n ≤ (l.length + 1) * (d + 2) + r.length ∧
      (b = true ↔ ∀ t : List A, t <:+ l → Q (update x i t)) ∧
      (loop P i).Run (.inl P.start) (atSuffix i x u l r) n b
        (atSuffix i x u (r.reverse ++ l) []) := by
  induction l generalizing r with
  | nil =>
    obtain ⟨n, b, hn, hb, hr⟩ := h [] List.suffix_rfl r
    cases b
    · refine ⟨_, false, ?_, by simpa using hb, inner P i hr (rewind P i x u [] r false)⟩
      simp only [List.length_nil, zero_add, one_mul]
      omega
    · refine ⟨_, true, ?_, by simpa using hb, inner P i hr (exhausted P i x u r)⟩
      simp only [List.length_nil, zero_add, one_mul]
      omega
  | cons a l ih =>
    obtain ⟨n, b, hn, hb, hr⟩ := h (a :: l) List.suffix_rfl r
    cases b
    · refine ⟨_, false, ?_, ?_, inner P i hr (rewind P i x u (a :: l) r false)⟩
      · rw [Nat.succ_mul]
        omega
      · exact ⟨fun he => (Bool.false_ne_true he).elim, fun hh => hb.mpr (hh _ List.suffix_rfl)⟩
    obtain ⟨m, c, hm, hc, ht⟩ :=
      ih (a :: r) fun t hs => h t (hs.trans (List.suffix_cons a l))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ht
    refine ⟨_, c, ?_, ?_, inner P i hr (.more (advance P i x u a l r) ht)⟩
    · rw [List.length_cons, Nat.succ_mul]
      rw [List.length_cons] at hm
      omega
    · refine hc.trans ⟨?_, fun hh t hs => hh t (hs.trans (List.suffix_cons a l))⟩
      intro hh t hs
      rcases List.suffix_cons_iff.mp hs with rfl | ht
      · exact hb.mp rfl
      · exact hh t ht

end Quantifier

open Quantifier Polynomial

/-- Universal quantification over all suffixes, including the empty one. A prefix stack
unused by the inner verifier suffices. The number of steps is at most
`(m + 1)(p(m) + 2)` for two words of length at most `m`. -/
theorem Tests.allSuffix {A I : Type} [DecidableEq I] {R : I → Prop} {Q : (I → List A) → Prop}
    (h : Tests R Q) (i : I) (hi : ¬ R i) :
    Tests (fun j => j = i ∨ R j) (fun x => ∀ t : List A, t <:+ x i → Q (update x i t)) := by
  obtain ⟨S, hS, P, p, hp⟩ := h
  refine ⟨S ⊕ Option Bool, inferInstance, loop P i, (X + 1) * (p + C 2), ?_⟩
  intro x u m hu hx
  have hu' := hu i (Or.inl rfl)
  have hu0 : update u i [] = u := by rw [← hu', update_eq_self]
  have run := loop_run P i x u (Q := Q) (p.eval m) (x i) [] (by
    intro t ht v
    apply hp
    · intro j hj
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      rw [update_of_ne hji]
      exact hu _ (Or.inr hj)
    · intro j
      by_cases hji : j = i
      · subst j
        rw [update_self]
        exact ht.length_le.trans (hx _)
      · rw [update_of_ne hji]
        exact hx _)
  obtain ⟨n, b, hn, hb, hrun⟩ := run
  refine ⟨n, b, ?_, hb, ?_⟩
  · simp only [eval_mul, eval_add, eval_X, eval_one, eval_C]
    simpa using hn.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right (p.eval m + 2) (Nat.add_le_add_right (hx i) 1)) 0)
  · change (loop P i).Run (.inl P.start) _ _ _ _
    simpa only [atSuffix, update_eq_self, hu0, List.reverse_nil, List.nil_append] using hrun

end NeuralCodes.Stack
