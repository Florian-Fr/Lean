module

public import NeuralCodes.StackTest

/-!
# Reusing two-cursor tests in the three-cursor verifier

Project a tuple of top symbols to the original cursors before each step, and issue a
stay operation on all three stacks of the unused cursor. The simulation preserves the
running time and does not require the extra stacks to be empty.
-/

@[expose] public section

namespace NeuralCodes.Stack

variable {A S I : Type}

private def extend (P : Program A (Keys I) S) : Program A (Keys (Option I)) S where
  start := P.start
  step s tops :=
    let t := P.step s (fun k => tops (some k.1, k.2))
    (t.1, fun k =>
      match k.1 with
      | none => .stay
      | some i => t.2 (i, k.2))

private def keep (z : Option Bool → List A) (x : Keys I → List A) :
    Keys (Option I) → List A := fun k =>
  match k.1 with
  | none => z k.2
  | some i => x (i, k.2)

private theorem extend_tick (P : Program A (Keys I) S) (s : S) (z : Option Bool → List A)
    (x : Keys I → List A) :
    (extend P).tick s (keep z x) = ((P.tick s x).1, keep z (P.tick s x).2) := by
  refine Prod.ext rfl ?_
  funext k
  rcases k with ⟨_ | i, j⟩ <;> rfl

private theorem extend_run {P : Program A (Keys I) S} {s : S} {x y : Keys I → List A}
    {n : ℕ} {b : Bool} (z : Option Bool → List A) (h : P.Run s x n b y) :
    (extend P).Run s (keep z x) n b (keep z y) := by
  induction h with
  | last h => exact .last (by rw [extend_tick, h])
  | more h _ ih => exact .more (by rw [extend_tick, h]) ih

private theorem extend_buf (x u : Option I → List A) :
    keep (fun j => buf x u (none, j))
      (buf (fun i => x (some i)) (fun i => u (some i))) = buf x u := by
  funext k
  rcases k with ⟨_ | i, j⟩ <;> rfl

/-- A two-cursor polynomial test is available to the verifier of Lemma 5.17 when the
third cursor and its buffers must be preserved. -/
theorem Tests.lift {R : Bool → Prop} {P : (Bool → List A) → Prop} (h : Tests R P) :
    Tests (fun i : Option Bool => ∃ b, i = some b ∧ R b) (fun x => P (fun b => x (some b))) := by
  obtain ⟨S, hS, M, p, hM⟩ := h
  refine ⟨S, hS, extend M, p, fun x u m hu hx => ?_⟩
  obtain ⟨n, b, hn, hb, hr⟩ := hM (fun i => x (some i)) (fun i => u (some i)) m
    (fun i hi => hu _ ⟨i, rfl, hi⟩) (fun i => hx (some i))
  refine ⟨n, b, hn, hb, ?_⟩
  have ht := extend_run (fun j => buf x u (none, j)) hr
  rwa [extend_buf] at ht

end NeuralCodes.Stack
