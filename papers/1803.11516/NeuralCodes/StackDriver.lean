module

public import NeuralCodes.StackProgram
public import NeuralCodes.StackCompile

/-!
# A stack machine for read-only incidence table tests

The driver initializes a prescribed family of stacks with copies of the input, runs a
Boolean program that restores its stacks, then clears the copies and writes the answer.
These three passes cost a total of `3n + 3` synchronous steps on an input of length `n`.
-/

@[expose] public section

namespace NeuralCodes.Stack.Program

namespace Driver

variable {A K S : Type} (P : Program A K S) (copies : K → Bool) (bit : Bool → A)

private abbrev Slot (K : Type) := Option (Option K)
private abbrev State (S : Type) := Bool ⊕ S ⊕ Bool

/-- The two auxiliary stacks hold the input and a reversed copy. -/
private def pack {α : Type} (w v : α) (x : K → α) : Slot K → α
  | none => w
  | some none => v
  | some (some k) => x k

private def fill (w : List A) : K → List A := fun k => if copies k then w else []

private def driver : Machine A (Slot K) (State S) where
  step
    | .inl false, t =>
      match t none with
      | some a => (some (.inl false), pack .pop (.push a) (fun _ => .stay))
      | none => (some (.inl true), fun _ => .stay)
    | .inl true, t =>
      match t (some none) with
      | some a => (some (.inl true),
          pack (.push a) .pop (fun k => if copies k then .push a else .stay))
      | none => (some (.inr (.inl P.start)), fun _ => .stay)
    | .inr (.inl s), t =>
      let r := P.step s (fun k => t (some (some k)))
      (some (.inr r.1), pack .stay .stay r.2)
    | .inr (.inr b), t =>
      match t none with
      | some _ => (some (.inr (.inr b)), fun _ => .pop)
      | none => (none, pack (.push (bit b)) .stay (fun _ => .stay))

private theorem read_step (w v : List A) (a : A) :
    (driver P copies bit).tick
      (some (.inl false), pack (a :: w) v (fun _ => [])) =
    (some (.inl false), pack w (a :: v) (fun _ => [])) := by
  refine Prod.ext rfl (funext fun k => ?_)
  rcases k with _ | (_ | k) <;> rfl

private theorem read_run (w v : List A) :
    (driver P copies bit).tick^[w.length + 1]
      (some (.inl false), pack w v (fun _ => [])) =
    (some (.inl true), pack [] (w.reverse ++ v) (fun _ => [])) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons, Function.iterate_succ_apply, read_step, ih]
    simp

private theorem copy_step (w v : List A) (a : A) :
    (driver P copies bit).tick (some (.inl true), pack v (a :: w) (fill copies v)) =
    (some (.inl true), pack (a :: v) w (fill copies (a :: v))) := by
  refine Prod.ext rfl (funext fun k => ?_)
  rcases k with _ | (_ | k)
  · rfl
  · rfl
  · change Op.act (if copies k then .push a else .stay)
      (fill copies v k) = fill copies (a :: v) k
    cases h : copies k <;> simp [fill, h, Op.act]

private theorem copy_run (w v : List A) :
    (driver P copies bit).tick^[w.length + 1]
      (some (.inl true), pack v w (fill copies v)) =
    (some (.inr (.inl P.start)), pack (w.reverse ++ v) [] (fill copies (w.reverse ++ v))) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons, Function.iterate_succ_apply, copy_step, ih]
    simp

private theorem run_step (w : List A) (s : S) (x : K → List A) :
    (driver P copies bit).tick (some (.inr (.inl s)), pack w [] x) =
    (some (.inr (P.tick s x).1), pack w [] (P.tick s x).2) := by
  refine Prod.ext rfl (funext fun k => ?_)
  rcases k with _ | (_ | k) <;> rfl

private theorem run (w : List A) {s : S} {x y : K → List A} {n : ℕ} {b : Bool}
    (h : P.Run s x n b y) :
    (driver P copies bit).tick^[n] (some (.inr (.inl s)), pack w [] x) =
    (some (.inr (.inr b)), pack w [] y) := by
  induction h with
  | last ht => rw [Function.iterate_one, run_step, ht]
  | more ht _ ih =>
    rw [Function.iterate_succ_apply, run_step, ht]
    exact ih

private theorem clear_step (w : List A) (a : A) (b : Bool) :
    (driver P copies bit).tick
      (some (.inr (.inr b)), pack (a :: w) [] (fill copies (a :: w))) =
    (some (.inr (.inr b)), pack w [] (fill copies w)) := by
  refine Prod.ext rfl (funext fun k => ?_)
  rcases k with _ | (_ | k)
  · rfl
  · rfl
  · change (fill copies (a :: w) k).tail = fill copies w k
    simp [fill, apply_ite List.tail]

private theorem clear_run [DecidableEq K] (w : List A) (b : Bool) :
    (driver P copies bit).tick^[w.length + 1]
      (some (.inr (.inr b)), pack w [] (fill copies w)) =
    (none, single none [bit b]) := by
  induction w with
  | nil =>
    refine Prod.ext rfl (funext fun k => ?_)
    rcases k with _ | (_ | k) <;> simp [Machine.tick, driver, pack, Op.act, fill, single]
  | cons a w ih =>
    rw [List.length_cons, Function.iterate_succ_apply, clear_step, ih]

private theorem execute [DecidableEq K] (w : List A) (n : ℕ) (b : Bool)
    (h : P.Run P.start (fill copies w) n b (fill copies w)) :
    (driver P copies bit).tick^[w.length + 1 + n + (w.length + 1) + (w.length + 1)]
      (some (.inl false), single none w) = (none, single none [bit b]) := by
  have hw : single (K := Slot K) none w = pack w [] (fun _ => []) := by
    funext k
    rcases k with _ | (_ | k) <;> simp [single, pack]
  have hc := copy_run P copies bit w.reverse []
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil,
    show fill copies ([] : List A) = fun _ => [] from by funext k; simp [fill]] at hc
  rw [hw, Function.iterate_add_apply, read_run, List.append_nil,
    Function.iterate_add_apply, hc, Function.iterate_add_apply, run P copies bit w h,
    clear_run]

private noncomputable def bound (p : Polynomial ℕ) : Polynomial ℕ :=
  p + Polynomial.C 3 * (Polynomial.X + Polynomial.C 1)

private theorem bounded [DecidableEq K] (f : List A → Bool) (p : Polynomial ℕ)
    (h : ∀ w, ∃ n ≤ p.eval w.length, P.Run P.start (fill copies w) n (f w) (fill copies w))
    (w : List A) :
    ∃ n ≤ (bound p).eval w.length,
      (driver P copies bit).tick^[n] (some (.inl false), single none w) =
        (none, single none [bit (f w)]) := by
  obtain ⟨n, hn, hr⟩ := h w
  refine ⟨_, ?_, execute P copies bit w n _ hr⟩
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

end Driver

/-- A Boolean test for Lemma 5.17 that runs in polynomial time on copies of its input and
restores those copies admits a polynomial time Mathlib machine with finite stack alphabets. -/
theorem compile {A K S : Type} [Fintype A] [Fintype K] [DecidableEq K] [Fintype S]
    (P : Program A K S) (copies : K → Bool) (bit : Bool → A) (f : List A → Bool)
    (p : Polynomial ℕ) (h : ∀ w, ∃ n ≤ p.eval w.length,
      P.Run P.start (fun k => if copies k then w else []) n (f w)
        (fun k => if copies k then w else [])) :
    ∃ T : Turing.TM2ComputableInPolyTime id id (fun w => [bit (f w)]),
      ∀ k, Finite (T.tm.Γ k) :=
  (Driver.driver P copies bit).compile (.inl false) none (fun w => [bit (f w)])
    (Driver.bound p) (Driver.bounded P copies bit f p h)

end NeuralCodes.Stack.Program
