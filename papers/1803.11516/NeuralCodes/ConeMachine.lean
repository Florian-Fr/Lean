module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# A linear time machine for the cone reductions

Rows of incidence vectors end in a delimiter. The machine produces two copies of the input,
inserting the bit of the cone vertex at the end of each row.
-/

@[expose] public section

namespace NeuralCodes

/-- Insert the bit of the cone vertex before each delimiter. -/
def tag (b : Bool) : Option Bool → List (Option Bool)
  | none => [some b, none]
  | some x => [some x]

/-- The tape transformation in the reductions of Theorems 4.3 and 5.18. -/
def coneTape (w : List (Option Bool)) :=
  w.flatMap (tag false) ++ w.flatMap (tag true)

private theorem length_tagged (b : Bool) (w : List (Option Bool)) :
    (w.flatMap (tag b)).length = w.length + w.count none := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [tag, ih] <;> omega

/-- The cone transformation of Theorems 4.3 and 5.18 makes two copies and adds one
bit per delimiter in each copy. -/
theorem length_coneTape (w : List (Option Bool)) :
    (coneTape w).length = 2 * (w.length + w.count none) := by
  simp only [coneTape, List.length_append, length_tagged, two_mul]

theorem length_coneTape_le (w : List (Option Bool)) :
    (coneTape w).length ≤ 4 * w.length := by
  rw [length_coneTape]
  have := List.count_le_length (a := (none : Option Bool)) (l := w)
  omega

open Turing Turing.TM2.Stmt

private abbrev Tape := List (Option Bool)

namespace ConeMachine

abbrev Instruction :=
  TM2.Stmt (fun _ : Option Bool => Option Bool) (Option Bool) (Option (Option Bool))

def nextPhase (l : Option Bool) : Instruction :=
  load (fun _ => none) (goto (fun _ => l))

/-- The three labels of the cone machine. The input stack `none` also serves as the
output stack. The first phase transfers its entries to both auxiliary stacks. The
second and third phases transfer each auxiliary stack back, inserting the prescribed
bits. Since the output grows at its front, the `true` copy is written first. -/
def program : Option Bool → Instruction
  | none =>
    pop none (fun _ x => x) <|
      branch Option.isSome
        (push (some true) Option.join <|
          push (some false) Option.join (nextPhase none))
        (nextPhase (some true))
  | some b =>
    pop (some b) (fun _ x => x) <|
      branch Option.isSome
        (push none Option.join <|
          branch (fun x => x.join.isNone)
            (push none (fun _ => some b) (nextPhase (some b)))
            (nextPhase (some b)))
        (if b then nextPhase (some false) else halt)

end ConeMachine

/-- The machine for the cone reductions of Theorems 4.3 and 5.18 of arXiv:1803.11516.
All three stacks have alphabet `Option Bool`. -/
def coneMachine : FinTM2 where
  K := Option Bool
  k₀ := none
  k₁ := none
  Γ _ := Option Bool
  Λ := Option Bool
  main := none
  σ := Option (Option Bool)
  initialState := none
  m := ConeMachine.program

private def cfg (l : Option (Option Bool)) (w x y : Tape) : coneMachine.Cfg :=
  ⟨l, none, fun k => match k with
    | none => w
    | some false => x
    | some true => y⟩

private def copying (w x y : Tape) := cfg (some none) w x y

private def writing (b : Bool) (w x y : Tape) :=
  if b then cfg (some (some true)) w y x else cfg (some (some false)) w x y

private def afterWrite (b : Bool) (w y : Tape) :=
  if b then writing false w y [] else cfg none w [] y

private def tick : Option coneMachine.Cfg → Option coneMachine.Cfg :=
  flip bind coneMachine.step

private theorem eq_cfg {x y : coneMachine.Cfg} (hl : x.l = y.l) (hv : x.var = y.var)
    (h : ∀ k, x.stk k = y.stk k) : x = y := by
  cases x
  cases y
  cases hl
  cases hv
  cases funext h
  rfl

private theorem copyStep (a : Option Bool) (w x y : Tape) :
    tick (some (copying (a :: w) x y)) = some (copying w (a :: x) (a :: y)) := by
  apply congrArg some
  refine eq_cfg rfl rfl ?_
  intro k
  rcases k with _ | (_ | _) <;> rfl

private theorem copyEnd (x y : Tape) :
    tick (some (copying [] x y)) = some (writing true [] y x) := by
  apply congrArg some
  refine eq_cfg rfl rfl ?_
  intro k
  rcases k with _ | (_ | _) <;> rfl

private theorem writeStep (b : Bool) (a : Option Bool) (w x y : Tape) :
    tick (some (writing b w (a :: x) y)) = some (writing b (tag b a ++ w) x y) := by
  cases b <;> cases a <;> apply congrArg some
  all_goals
    refine eq_cfg rfl rfl ?_
    intro k
    rcases k with _ | (_ | _) <;> rfl

private theorem writeEnd (b : Bool) (w y : Tape) :
    tick (some (writing b w [] y)) = some (afterWrite b w y) := by
  cases b <;> apply congrArg some
  all_goals
    refine eq_cfg rfl rfl ?_
    intro k
    rcases k with _ | (_ | _) <;> rfl

private theorem copyRun (w x y : Tape) :
    tick^[w.length + 1] (some (copying w x y)) =
      some (writing true [] (w.reverse ++ y) (w.reverse ++ x)) := by
  induction w generalizing x y with
  | nil => exact copyEnd x y
  | cons a w ih =>
    rw [List.length_cons, Function.iterate_succ_apply, copyStep, ih]
    simp

private theorem writeRun (b : Bool) (w x y : Tape) :
    tick^[x.length + 1] (some (writing b w x y)) =
      some (afterWrite b (x.reverse.flatMap (tag b) ++ w) y) := by
  induction x generalizing w with
  | nil => exact writeEnd b w y
  | cons a x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, writeStep, ih]
    simp

private theorem transfer (b : Bool) (w x y : Tape) :
    tick^[x.length + 1] (some (writing b w x.reverse y)) =
      some (afterWrite b (x.flatMap (tag b) ++ w) y) := by
  simpa using writeRun b w x.reverse y

/-- The cone machine reaches its halting configuration in three passes,
with one extra step per pass to detect the end of a stack. -/
theorem coneMachine_run (w : List (Option Bool)) :
    (flip bind coneMachine.step)^[3 * w.length + 3] (some (initList coneMachine w)) =
      some (haltList coneMachine (coneTape w)) := by
  have h : initList coneMachine w = copying w [] [] := by
    refine eq_cfg rfl rfl ?_
    rintro (_ | (_ | _)) <;> rfl
  rw [h]
  change tick^[3 * w.length + 3] _ = _
  rw [show 3 * w.length + 3 = (w.length + 1) + (w.length + 1) + (w.length + 1) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, copyRun, List.append_nil,
    transfer, List.append_nil]
  change tick^[w.length + 1] (some (writing false _ w.reverse [])) = _
  rw [transfer]
  apply congrArg some
  refine eq_cfg rfl rfl ?_
  rintro (_ | (_ | _)) <;> rfl

/-- The linear running time of the cone reductions of Theorems 4.3 and 5.18. -/
def coneMachine_time (w : List (Option Bool)) :
    TM2OutputsInTime coneMachine w (some (coneTape w)) (3 * w.length + 3) where
  steps := 3 * w.length + 3
  evals_in_steps := coneMachine_run w
  steps_le_m := le_rfl

/-- The cone tape transformation in Mathlib's polynomial time model. -/
noncomputable def coneTapePolyTime : TM2ComputableInPolyTime id id coneTape where
  tm := coneMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
  outputsFun w := by
    change TM2OutputsInTime coneMachine (w.map (@id (Option Bool)))
      (some ((coneTape w).map (@id (Option Bool)))) _
    erw [List.map_id, List.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact coneMachine_time w

end NeuralCodes
