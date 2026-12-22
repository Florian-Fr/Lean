module

public import NeuralCodes.StackModel

/-!
# Compilation of synchronous stack operations for Lemma 5.17

Each synchronous transition reads the tops of the stacks into a finite register,
dispatches on their joint value, and then updates all stacks. Since the number of stacks
and the alphabet are finite, these operations fit together in one TM2 statement. The
register is cleared before each jump or halt.
-/

@[expose] public section

noncomputable section

namespace NeuralCodes.Stack.Machine

open Turing Turing.TM2.Stmt

variable {A K S : Type}

private abbrev Reg (A K : Type) := K → Option A
private abbrev Code (A K S : Type) := TM2.Stmt (fun _ : K => A) S (Reg A K)
private abbrev Cfg (A K S : Type) := TM2.Cfg (fun _ : K => A) S (Reg A K)

variable [DecidableEq K]

private def read : List K → Code A K S → Code A K S
  | [], p => p
  | i :: is, p => peek i (fun r x => Function.update r i x) (read is p)

private theorem step_read (is : List K) (p : Code A K S) (r : Reg A K) (w : K → List A) :
    TM2.stepAux (read is p) r w =
    TM2.stepAux p (fun j => if j ∈ is then (w j).head? else r j) w := by
  induction is generalizing r with
  | nil => simp [read]
  | cons i is ih =>
    rw [read, TM2.stepAux, ih]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]

private def write (ops : K → Op A) : List K → Code A K S → Code A K S
  | [], p => p
  | i :: is, p =>
    let q := write ops is p
    match ops i with
    | .stay => q
    | .pop => pop i (fun r _ => r) q
    | .push a => push i (fun _ => a) q

private theorem step_write (ops : K → Op A) (is : List K) (h : is.Nodup) (p : Code A K S)
    (r : Reg A K) (w : K → List A) :
    TM2.stepAux (write ops is p) r w =
    TM2.stepAux p r (fun j => if j ∈ is then (ops j).act (w j) else w j) := by
  induction is generalizing w with
  | nil => simp [write]
  | cons i is ih =>
    obtain ⟨hi, h⟩ := List.nodup_cons.mp h
    have he : TM2.stepAux (write ops (i :: is) p) r w =
        TM2.stepAux (write ops is p) r (Function.update w i ((ops i).act (w i))) := by
      cases ho : ops i <;> simp [write, ho, Op.act]
    rw [he, ih h]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]

open Classical in
private def dispatch (p : Reg A K → Code A K S) : List (Reg A K) → Code A K S
  | [] => halt
  | v :: vs => branch (fun r => decide (r = v)) (p v) (dispatch p vs)

private theorem step_dispatch (p : Reg A K → Code A K S) (vs : List (Reg A K))
    (r : Reg A K) (hr : r ∈ vs) (w : K → List A) :
    TM2.stepAux (dispatch p vs) r w = TM2.stepAux (p r) r w := by
  induction vs with
  | nil => simp at hr
  | cons v vs ih =>
    by_cases h : r = v
    · subst r
      simp [dispatch]
    · simp [dispatch, h, ih ((List.mem_cons.mp hr).resolve_left h)]

private def finish (l : Option S) : Code A K S :=
  load (fun _ _ => none) (match l with
    | none => halt
    | some s => goto (fun _ => s))

private theorem step_finish (l : Option S) (r : Reg A K) (w : K → List A) :
    TM2.stepAux (finish l) r w = ⟨l, fun _ => none, w⟩ := by
  cases l <;> rfl

variable [Fintype A] [Fintype K]

private def program (M : Machine A K S) (s : S) : Code A K S :=
  read Finset.univ.toList <| dispatch (fun r =>
    write (M.step s r).2 Finset.univ.toList (finish (M.step s r).1)) Finset.univ.toList

private def encode (c : Option S × (K → List A)) : Cfg A K S :=
  ⟨c.1, fun _ => none, c.2⟩

private theorem step_program (M : Machine A K S) (s : S) (w : K → List A) :
    TM2.step (program M) (encode (some s, w)) = some (encode (M.tick (some s, w))) := by
  rw [encode, TM2.step, program, step_read, step_dispatch _ _ _ (by simp),
    step_write _ _ (Finset.nodup_toList _), step_finish]
  simp [encode, tick]

/-- The translated program stops at the first occurrence of the halt label. -/
private theorem run (M : Machine A K S) (n : ℕ) (c : Option S × (K → List A))
    (u : K → List A) (h : M.tick^[n] c = (none, u)) :
    ∃ j ≤ n, (flip bind (TM2.step (program M)))^[j] (some (encode c)) =
      some (encode (none, u)) := by
  induction n generalizing c with
  | zero => exact ⟨0, le_rfl, congrArg (fun x => some (encode x)) h⟩
  | succ n ih =>
    rcases c with ⟨_ | s, w⟩
    · have he : M.tick (none, w) = (none, w) := rfl
      rw [Function.iterate_fixed he] at h
      exact ⟨0, Nat.zero_le _, congrArg (fun x => some (encode x)) h⟩
    · rw [Function.iterate_succ_apply] at h
      obtain ⟨j, hj, hr⟩ := ih _ h
      refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
      rw [Function.iterate_succ_apply]
      change (flip bind (TM2.step (program M)))^[j]
        (TM2.step (program M) (encode (some s, w))) = _
      rw [step_program, hr]

variable [Fintype S]

/-- All stacks of the translated machine have the same finite alphabet. -/
private def compiled (M : Machine A K S) (s : S) (k : K) : FinTM2 where
  K := K
  k₀ := k
  k₁ := k
  Γ _ := A
  Λ := S
  main := s
  σ := Reg A K
  initialState _ := none
  m := program M

private theorem init_compiled (M : Machine A K S) (s : S) (k : K) (w : List A) :
    initList (compiled M s k) w = encode (some s, single k w) := by
  apply congrArg (fun v : K → List A => TM2.Cfg.mk (Γ := fun _ => A)
    (Λ := S) (σ := Reg A K) (some s) (fun _ => none) v)
  funext i
  unfold single
  split_ifs with hi
  · subst i
    simp [compiled]
    rfl
  · change i ≠ k at hi
    exact (ite_eq_right hi).symm

private theorem halt_compiled (M : Machine A K S) (s : S) (k : K) (w : List A) :
    haltList (compiled M s k) w = encode (none, single k w) := by
  apply congrArg (fun v : K → List A => TM2.Cfg.mk (Γ := fun _ => A)
    (Λ := S) (σ := Reg A K) none (fun _ => none) v)
  exact congrArg TM2.Cfg.stk (init_compiled M s k w)

/-- A polynomial time synchronous stack program for the verifier of Lemma 5.17
gives a Mathlib polynomial time machine with the same bound. -/
theorem compile (M : Machine A K S) (s : S) (k : K) (f : List A → List A) (p : Polynomial ℕ)
    (h : ∀ w, ∃ n ≤ p.eval w.length, M.tick^[n] (some s, single k w) = (none, single k (f w))) :
    ∃ T : TM2ComputableInPolyTime id id f, ∀ i, Finite (T.tm.Γ i) := by
  choose n hn hrun using h
  choose j hj htm using fun w => run M (n w) _ _ (hrun w)
  refine ⟨{ tm := compiled M s k
            inputAlphabet := Equiv.refl _
            outputAlphabet := Equiv.refl _
            time := p
            outputsFun := fun w => ?_ }, fun _ => (inferInstance : Finite A)⟩
  change TM2OutputsInTime (compiled M s k) (w.map id) (some ((f w).map id)) (p.eval w.length)
  erw [List.map_id, List.map_id]
  refine ⟨⟨j w, ?_⟩, (hj w).trans (hn w)⟩
  erw [init_compiled, Option.map_some, halt_compiled]
  exact htm w

end NeuralCodes.Stack.Machine
