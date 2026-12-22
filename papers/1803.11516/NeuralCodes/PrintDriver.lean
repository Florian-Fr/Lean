module

public import NeuralCodes.Writer
public import NeuralCodes.StackCompile
public import NeuralCodes.InputBridge
public import NeuralCodes.Incidence

/-!
# From suffix output programs to polynomial time machines

The output stack also serves as temporary storage while making copies of the input.
The driver restores the input, runs the program, and clears the input and its copies in
parallel. Transferring the output back to the input stack gives the printed word in order.
Its length is at most the number of steps taken by the program.
-/

@[expose] public section

namespace NeuralCodes.Stack

variable {A K S : Type}

/-- A stack grows by at most one symbol per step. -/
theorem Program.Run.length_le {P : Program A K S} {s x y n b}
    (h : P.Run s x n b y) (k : K) : (y k).length ≤ (x k).length + n := by
  have one (s : S) (x : K → List A) :
      ((P.tick s x).2 k).length ≤ (x k).length + 1 := by
    unfold Program.tick
    dsimp only
    cases (P.step s (fun i => (x i).head?)).2 k <;> simp [Op.act]
    omega
  induction h with
  | @last s x _ _ ht =>
    have hl := one s x
    rw [ht] at hl
    exact hl
  | @more s x _ _ _ _ _ ht _ ih =>
    have hl := one s x
    rw [ht] at hl
    dsimp only at hl
    omega

namespace Prints

private abbrev State (S : Type) := Bool ⊕ S ⊕ Bool

/-- Enter the next control state of the program or start clearing the copies. -/
private def resume (r : S ⊕ Bool) : State S := .inr (r.map id (fun _ => false))

private def outer {V : Type} (w : V) (x : Option K → V) : Option (Option K) → V
  | none => w
  | some k => x k

private def pack {V : Type} (w v : V) (x : K → V) : Option (Option K) → V :=
  outer w (fun k => k.elim v x)

variable (P : Program A (Option K) S) (copies : K → Bool)

private def bufOf (w v : List A) : Option K → List A
  | none => v
  | some k => if copies k then w else []

private def driver : Machine A (Option (Option K)) (State S) where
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
      let r := P.step s (fun k => t (some k))
      (some (resume r.1), outer .stay r.2)
    | .inr (.inr false), t =>
      match t none with
      | some _ => (some (.inr (.inr false)), pack .pop .stay (fun _ => .pop))
      | none => (some (.inr (.inr true)), fun _ => .stay)
    | .inr (.inr true), t =>
      match t (some none) with
      | some a => (some (.inr (.inr true)), pack (.push a) .pop (fun _ => .stay))
      | none => (none, fun _ => .stay)

private theorem read_run (w v : List A) :
    (driver P copies).tick^[w.length + 1]
      (some (.inl false), pack w v (fun _ => [])) =
    (some (.inl true), pack [] (w.reverse ++ v) (fun _ => [])) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    have hs : (driver P copies).tick (some (.inl false), pack (a :: w) v (fun _ => [])) =
        (some (.inl false), pack w (a :: v) (fun _ => [])) := by
      refine Prod.ext rfl (funext fun k => ?_)
      rcases k with _ | (_ | k) <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, hs, ih]
    simp

private theorem copy_run (w v : List A) :
    (driver P copies).tick^[w.length + 1]
      (some (.inl true), outer v (bufOf copies v w)) =
    (some (.inr (.inl P.start)),
      outer (w.reverse ++ v) (bufOf copies (w.reverse ++ v) [])) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    have hs : (driver P copies).tick (some (.inl true), outer v (bufOf copies v (a :: w))) =
        (some (.inl true), outer (a :: v) (bufOf copies (a :: v) w)) := by
      refine Prod.ext rfl (funext fun k => ?_)
      rcases k with _ | (_ | k)
      · rfl
      · rfl
      · change Op.act (if copies k then .push a else .stay)
          (if copies k then v else []) = if copies k then a :: v else []
        cases copies k <;> simp [Op.act]
    rw [List.length_cons, Function.iterate_succ_apply, hs, ih]
    simp

private theorem work (w : List A) {s : S} {x y : Option K → List A} {n : ℕ} {b : Bool}
    (h : P.Run s x n b y) :
    (driver P copies).tick^[n] (some (.inr (.inl s)), outer w x) =
    (some (.inr (.inr false)), outer w y) := by
  have hs (s : S) (x : Option K → List A) :
      (driver P copies).tick (some (.inr (.inl s)), outer w x) =
        (some (resume (P.tick s x).1), outer w (P.tick s x).2) := by
    refine Prod.ext rfl (funext fun k => ?_)
    cases k <;> rfl
  induction h with
  | last ht => rw [Function.iterate_one, hs, ht]; rfl
  | more ht _ ih =>
    rw [Function.iterate_succ_apply, hs, ht]
    exact ih

private theorem clear_run (w z : List A) :
    (driver P copies).tick^[w.length + 1]
      (some (.inr (.inr false)), outer w (bufOf copies w z)) =
    (some (.inr (.inr true)), pack [] z (fun _ => [])) := by
  induction w with
  | nil =>
    refine Prod.ext rfl (funext fun k => ?_)
    rcases k with _ | (_ | k) <;> simp [Machine.tick, driver, pack, outer, Op.act, bufOf]
  | cons a w ih =>
    have hs : (driver P copies).tick
        (some (.inr (.inr false)), outer (a :: w) (bufOf copies (a :: w) z)) =
        (some (.inr (.inr false)), outer w (bufOf copies w z)) := by
      refine Prod.ext rfl (funext fun k => ?_)
      rcases k with _ | (_ | k)
      · rfl
      · rfl
      · change List.tail (if copies k then a :: w else []) = if copies k then w else []
        cases copies k <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, hs, ih]

private theorem write_run [DecidableEq K] (w v : List A) :
    (driver P copies).tick^[w.length + 1]
      (some (.inr (.inr true)), pack v w (fun _ => [])) =
    (none, single none (w.reverse ++ v)) := by
  induction w generalizing v with
  | nil =>
    refine Prod.ext rfl (funext fun k => ?_)
    rcases k with _ | (_ | k) <;> simp [Machine.tick, driver, pack, outer, Op.act, single]
  | cons a w ih =>
    have hs : (driver P copies).tick
        (some (.inr (.inr true)), pack v (a :: w) (fun _ => [])) =
        (some (.inr (.inr true)), pack (a :: v) w (fun _ => [])) := by
      refine Prod.ext rfl (funext fun k => ?_)
      rcases k with _ | (_ | k) <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, hs, ih]
    simp

private theorem execute [DecidableEq K] (w v : List A) {n b}
    (h : P.Run P.start (bufOf copies w []) n b (bufOf copies w v.reverse)) :
    (driver P copies).tick^[v.length + 1 + (w.length + 1) + n + (w.length + 1) + (w.length + 1)]
      (some (.inl false), single none w) = (none, single none v) := by
  have hw : single (K := Option (Option K)) none w = pack w [] (fun _ => []) := by
    funext k
    rcases k with _ | (_ | k) <;> simp [single, pack, outer]
  have hm : outer [] (bufOf copies ([] : List A) w.reverse) =
      pack [] w.reverse (fun _ => []) := by
    funext k
    rcases k with _ | (_ | k) <;> simp [outer, bufOf, pack]
  have hc := copy_run P copies w.reverse []
  rw [hm, List.reverse_reverse, List.length_reverse, List.append_nil] at hc
  have hz := write_run P copies v.reverse []
  rw [List.reverse_reverse, List.length_reverse, List.append_nil] at hz
  rw [hw, Function.iterate_add_apply, read_run, List.append_nil, Function.iterate_add_apply,
    hc, Function.iterate_add_apply, work P copies w h, Function.iterate_add_apply, clear_run, hz]

variable {I : Type}

private theorem buf_eq (w v : List A) :
    outBuf (fun _ : I => w) (fun _ => []) v =
      bufOf (fun k : Keys I => k.2.isNone) w v := by
  funext k
  rcases k with _ | ⟨_, _ | (_ | _)⟩ <;> rfl

open Polynomial

/-- A word printed by a polynomial program on copies of its input can be computed by
a polynomial time machine with finite stack alphabets. -/
theorem homogeneous [Fintype A] [Fintype I] [DecidableEq I]
    {R : I → Prop} {f : (I → List A) → List A} (h : Prints R f) :
    ∃ T : Turing.TM2ComputableInPolyTime id id (fun w : List A => f (fun _ => w)),
      ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨S, hS, M, p, hp⟩ := h
  let c := fun k : Keys I => k.2.isNone
  apply (driver M c).compile (.inl false) none _ (p + p + C 3 * X + C 4)
  intro w
  obtain ⟨n, b, hn, hr⟩ :=
    hp (fun _ => w) (fun _ => []) w.length (fun _ _ => rfl) (fun _ => le_rfl) []
  have hb := hr.length_le none
  simp only [outBuf, List.length_append, List.length_reverse, List.length_nil, Nat.add_zero,
    Nat.zero_add] at hb
  rw [buf_eq, List.append_nil, buf_eq] at hr
  refine ⟨_, ?_, execute M c _ _ hr⟩
  simp only [eval_add, eval_mul, eval_X, eval_C]
  omega

/-- Use binary inputs with cursors carrying the corresponding incidence symbols. -/
theorem machine [Fintype I] [DecidableEq I]
    {R : I → Prop} {f : (I → Tape) → Tape} (h : Prints R f) :
    ∃ T : Turing.TM2ComputableInPolyTime id id (fun w : List Bool => f (fun _ => w.map some)),
      ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨T, hT⟩ := h.homogeneous
  exact preMap some T hT

end Prints

end NeuralCodes.Stack
