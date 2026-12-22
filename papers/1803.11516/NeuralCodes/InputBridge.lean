module

public import NeuralCodes.ConeComposition

/-!
# Mapping the input alphabet of a stack machine

The machine copies the word to a spare stack, translates each symbol on the way back
and starts the supplied program with its original registers and stack contents. Each
pass costs one step per input symbol and a final step to detect an empty stack.
-/

@[expose] public section

open Turing Turing.TM2 Turing.TM2.Stmt

namespace NeuralCodes
namespace InputBridge

noncomputable section

variable (M : FinTM2) (A : Type)

private abbrev Reg := M.σ × Option A
private abbrev Label := M.Λ ⊕ Bool

private def Alphabet : M.K ⊕ Bool → Type
  | .inl k => M.Γ k
  | .inr _ => A

private def core : ConeComposition.Phase M (Alphabet M A) (Label M) (Reg M A) where
  slot := Sum.inl
  inj := Sum.inl_injective
  alphabet _ := Equiv.refl _
  label := Sum.inl
  stop := none
  store x := (x, none)
  read := Prod.fst
  read_store _ := rfl

private abbrev Code := Stmt (Alphabet M A) (Label M) (Reg M A)

variable {A} (i : A → M.Γ M.k₀)

private def jump (l : Label M) : Code M A :=
  load (fun _ => (M.initialState, none)) (goto (fun _ => l))

/-- The push instruction is unreachable if there are no input symbols. -/
private def transfer (b : Bool) (k : M.K ⊕ Bool) (f : A → Alphabet M A k)
    (exit : Label M) : Code M A := by
  classical
  exact pop (.inr b) (fun s x => (s.1, x)) <|
    branch (fun s => s.2.isSome)
      (if h : Nonempty A then
        push k (fun s => f (s.2.getD (Classical.choice h))) (jump M (.inr b))
      else halt) (jump M exit)

private def program : Label M → Code M A
  | .inl l => (core M A).translate (M.m l)
  | .inr false => transfer M false (.inr true) id (.inr true)
  | .inr true => transfer M true (.inl M.k₀) i (.inl M.main)

variable [Fintype A]

private def machine : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := M.K ⊕ Bool
    k₀ := .inr false
    k₁ := .inl M.k₁
    Γ := Alphabet M A
    Λ := Label M
    main := .inr false
    σ := Reg M A
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype A)
    m := program M i }

private def cfg (l : Label M) (x y : List A) (z : List (M.Γ M.k₀)) : (machine M i).Cfg :=
  ⟨some l, (M.initialState, none), fun k => match k with
    | .inl j => (initList M z).stk j
    | .inr false => x
    | .inr true => y⟩

private def tick : Option (machine M i).Cfg → Option (machine M i).Cfg :=
  flip bind (machine M i).step

private theorem eq_cfg {x y : (machine M i).Cfg} (hl : x.l = y.l) (hv : x.var = y.var)
    (h : ∀ k, x.stk k = y.stk k) : x = y := by
  cases x
  cases y
  cases hl
  cases hv
  cases funext h
  rfl

private theorem copyStep (a : A) (x y : List A) :
    tick M i (some (cfg M i (.inr false) (a :: x) y [])) =
      some (cfg M i (.inr false) x (a :: y) []) := by
  change some (stepAux (transfer M false (.inr true) (@id A) (.inr true)) _ _) = _
  unfold transfer
  rw [dite_eq_left (show Nonempty A from ⟨a⟩)]
  apply congrArg some
  refine eq_cfg M i rfl rfl ?_
  rintro (j | (_ | _)) <;> rfl

private theorem writeStep (a : A) (y : List A) (z : List (M.Γ M.k₀)) :
    tick M i (some (cfg M i (.inr true) [] (a :: y) z)) =
      some (cfg M i (.inr true) [] y (i a :: z)) := by
  change some (stepAux (transfer M true (.inl M.k₀) i (.inl M.main)) _ _) = _
  unfold transfer
  rw [dite_eq_left (show Nonempty A from ⟨a⟩)]
  apply congrArg some
  refine eq_cfg M i rfl rfl ?_
  rintro (j | (_ | _))
  · by_cases h : j = M.k₀
    · subst j
      simp [Option.isSome, List.head?, stepAux, cfg, jump, initList, machine]
      rfl
    · simp [Option.isSome, List.head?, stepAux, cfg, jump, initList, machine, h]
      rfl
  all_goals rfl

private theorem copyRun (x y : List A) :
    (tick M i)^[x.length + 1] (some (cfg M i (.inr false) x y [])) =
      some (cfg M i (.inr true) [] (x.reverse ++ y) []) := by
  induction x generalizing y with
  | nil =>
    apply congrArg some
    refine eq_cfg M i rfl rfl ?_
    rintro (j | (_ | _)) <;> rfl
  | cons a x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, copyStep, ih]
    simp

private theorem writeRun (y : List A) (z : List (M.Γ M.k₀)) :
    (tick M i)^[y.length + 1] (some (cfg M i (.inr true) [] y z)) =
      some (cfg M i (.inl M.main) [] [] (y.reverse.map i ++ z)) := by
  induction y generalizing z with
  | nil =>
    apply congrArg some
    refine eq_cfg M i rfl rfl ?_
    rintro (j | (_ | _)) <;> rfl
  | cons a y ih =>
    rw [List.length_cons, Function.iterate_succ_apply, writeStep, ih]
    simp

private theorem enter (x : List A) :
    initList (machine M i) x = cfg M i (.inr false) x [] [] := by
  refine eq_cfg M i rfl rfl ?_
  rintro (k | (_ | _))
  · by_cases he : k = M.k₀
    · subst k
      simp [cfg, machine, initList]
      rfl
    · simp [cfg, machine, initList, he]
      rfl
  all_goals rfl

private theorem start (x : List (M.Γ M.k₀)) :
    cfg M i (.inl M.main) [] [] x = (core M A).liftCfg (initList M x) := by
  refine eq_cfg M i rfl rfl ?_
  rintro (k | b)
  · change (initList M x).stk k = (core M A).liftStacks _ ((core M A).slot k)
    rw [ConeComposition.Phase.at_slot]
    exact (List.map_id _).symm
  · cases b <;> exact ((core M A).outside (initList M x).stk (j := .inr _) (by simp [core])).symm

private theorem finish (y : List (M.Γ M.k₁)) :
    (core M A).liftCfg (haltList M y) = haltList (machine M i) y := by
  refine eq_cfg M i rfl rfl ?_
  rintro (k | b)
  · change (core M A).liftStacks _ ((core M A).slot k) = _
    rw [ConeComposition.Phase.at_slot]
    erw [List.map_id]
    by_cases he : k = M.k₁
    · subst k
      simp [machine, haltList]
      rfl
    · simp [machine, haltList, he]
      rfl
  · exact (core M A).outside _ (j := .inr b) (by simp [core])

private theorem run (x : List A) (y : List (M.Γ M.k₁)) (n : ℕ)
    (h : (flip bind M.step)^[n] (some (initList M (x.map i))) = some (haltList M y)) :
    (tick M i)^[n + (x.length + 1) + (x.length + 1)]
      (some (initList (machine M i) x)) = some (haltList (machine M i) y) := by
  have hm := (core M A).run (program M i) (fun _ => rfl) n _ _ h
  have ht := writeRun M i x.reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at ht
  rw [enter, Function.iterate_add_apply, Function.iterate_add_apply, copyRun, List.append_nil,
    ht, start, ← finish]
  exact hm

end
end InputBridge

open InputBridge

/-- Precomposing with a letter map preserves polynomial time and finiteness of all
stack alphabets, with two additional passes over the input. -/
theorem preMap {A B C : Type} [Fintype A] (i : A → B) {f : List B → List C}
    (M : TM2ComputableInPolyTime id id f) (hM : ∀ k, Finite (M.tm.Γ k)) :
    ∃ T : TM2ComputableInPolyTime id id (fun w : List A => f (w.map i)),
      ∀ k, Finite (T.tm.Γ k) := by
  let j := M.inputAlphabet.invFun ∘ i
  refine ⟨{ tm := machine M.tm j
            inputAlphabet := Equiv.refl _
            outputAlphabet := M.outputAlphabet
            time := M.time + (Polynomial.X + 1) + (Polynomial.X + 1)
            outputsFun := fun w => ?_ }, ?_⟩
  · change TM2OutputsInTime (machine M.tm j) (w.map id)
      (some ((f (w.map i)).map M.outputAlphabet.invFun))
      ((M.time + (Polynomial.X + 1) + (Polynomial.X + 1)).eval w.length)
    erw [List.map_id]
    have h := M.outputsFun (w.map i)
    have ht := h.steps_le_m
    change h.steps ≤ M.time.eval (w.map i).length at ht
    rw [List.length_map] at ht
    refine ⟨⟨_, run M.tm j w _ h.steps ?_⟩, ?_⟩
    · unfold j
      rw [← List.map_map]
      exact h.evals_in_steps
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
  · rintro (k | _)
    · exact hM k
    exact inferInstanceAs (Finite A)

end NeuralCodes
