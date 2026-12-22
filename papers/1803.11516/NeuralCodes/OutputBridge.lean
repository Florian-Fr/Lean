module

public import NeuralCodes.CursorLoop

/-!
# Mapping the output alphabet of a stack machine

After a polynomial time machine halts, two transfers suffice to translate its output
letter by letter. The length bound from the cone machine applies to the first phase.
This gives binary functions from programs that print bits on the incidence alphabet.
-/

@[expose] public section

open Turing Turing.TM2 Turing.TM2.Stmt

namespace NeuralCodes
namespace OutputBridge

noncomputable section

variable (M : FinTM2) (C : Type)

private abbrev Sym := M.Γ M.k₁
private abbrev Reg := M.σ × Option (Sym M)
private abbrev Label := M.Λ ⊕ Bool

private def Alphabet : M.K ⊕ Bool → Type
  | .inl k => M.Γ k
  | .inr false => Sym M
  | .inr true => C

private def core : ConeComposition.Phase M (Alphabet M C) (Label M) (Reg M) where
  slot := Sum.inl
  inj := Sum.inl_injective
  alphabet _ := Equiv.refl _
  label := Sum.inl
  stop := some (.inr false)
  store x := (x, none)
  read := Prod.fst
  read_store _ := rfl

private abbrev Code := Stmt (Alphabet M C) (Label M) (Reg M)

variable {C} (g : M.Γ M.k₁ → C)

private def jump (l : Option Bool) : Code M C :=
  load (fun _ => (M.initialState, none))
    (match l with | none => halt | some b => goto (fun _ => .inr b))

private def transfer (b : Bool) (k : M.K ⊕ Bool) (read : Alphabet M C k → Sym M)
    (f : Sym M → Alphabet M C (.inr b)) (exit : Option Bool) : Code M C := by
  classical
  exact pop k (fun s x => (s.1, x.map read)) <|
    branch (fun s => s.2.isSome)
      (if h : Nonempty (Sym M) then
        push (.inr b) (fun s => f (s.2.getD (Classical.choice h))) (jump M (some b))
      else halt) (jump M exit)

private def program : Label M → Code M C
  | .inl l => (core M C).translate (M.m l)
  | .inr false => transfer M (C := C) false (.inl M.k₁) id id (some true)
  | .inr true => transfer M (C := C) true (.inr false) id g none

variable [Fintype (M.Γ M.k₁)]

private def machine : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := M.K ⊕ Bool
    k₀ := .inl M.k₀
    k₁ := .inr true
    Γ := Alphabet M C
    Λ := Label M
    main := .inl M.main
    σ := Reg M
    initialState := (M.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := program M g }

private def cfg (b : Option Bool) (x y : List (Sym M)) (z : List C) : (machine M g).Cfg :=
  ⟨b.map Sum.inr, (M.initialState, none), fun k => match k with
    | .inl j => (haltList M x).stk j
    | .inr false => y
    | .inr true => z⟩

private def tick : Option (machine M g).Cfg → Option (machine M g).Cfg :=
  flip bind (machine M g).step

private theorem eq_cfg {x y : (machine M g).Cfg} (hl : x.l = y.l) (hv : x.var = y.var)
    (h : ∀ k, x.stk k = y.stk k) : x = y := by
  cases x
  cases y
  cases hl
  cases hv
  cases funext h
  rfl

private theorem copyStep (a : Sym M) (x y : List (Sym M)) :
    tick M g (some (cfg M g (some false) (a :: x) y [])) =
      some (cfg M g (some false) x (a :: y) []) := by
  let S : ∀ k, List (Alphabet M C k) := (cfg M g (some false) (a :: x) y []).stk
  have hs : S (.inl M.k₁) = a :: x := by simp [S, cfg, haltList]; rfl
  change some (stepAux (transfer M (C := C) false (.inl M.k₁) id id (some true))
    (M.initialState, none) S) = _
  unfold transfer
  erw [dite_eq_left (show Nonempty (Sym M) from ⟨a⟩), stepAux, hs]
  apply congrArg some
  refine eq_cfg M g rfl rfl ?_
  rintro (j | (_ | _))
  · by_cases h : j = M.k₁
    · subst j
      simp [Option.isSome, Option.map, List.head?, stepAux, cfg, jump, haltList, S]
      erw [Function.update_self]
      rfl
    · simp [Option.isSome, Option.map, List.head?, stepAux, cfg, jump, haltList, S, h]
      erw [Function.update_of_ne (show (Sum.inl j : M.K ⊕ Bool) ≠ .inl M.k₁ by simp [h])]
      simp [h]
      rfl
  all_goals rfl

private theorem writeStep (a : Sym M) (y : List (Sym M)) (z : List C) :
    tick M g (some (cfg M g (some true) [] (a :: y) z)) =
      some (cfg M g (some true) [] y (g a :: z)) := by
  change some (stepAux (transfer M (C := C) true (.inr false) id g none) _ _) = _
  unfold transfer
  rw [dite_eq_left (show Nonempty (Sym M) from ⟨a⟩)]
  apply congrArg some
  refine eq_cfg M g rfl rfl ?_
  rintro (j | (_ | _)) <;> rfl

private theorem copyEnd (y : List (Sym M)) :
    tick M g (some (cfg M g (some false) [] y [])) =
      some (cfg M g (some true) [] y []) := by
  let S : ∀ k, List (Alphabet M C k) := (cfg M g (some false) [] y []).stk
  have hs : S (.inl M.k₁) = [] := by simp [S, cfg, haltList]; rfl
  change some (stepAux (transfer M (C := C) false (.inl M.k₁) id id (some true))
    (M.initialState, none) S) = _
  unfold transfer
  erw [stepAux, hs]
  have h : Function.update S (.inl M.k₁) [] = S := by
    rw [← hs, Function.update_eq_self]
  change some (Cfg.mk _ _ (Function.update S (.inl M.k₁) [])) = _
  rw [h]
  rfl

private theorem copyRun (x y : List (Sym M)) :
    (tick M g)^[x.length + 1] (some (cfg M g (some false) x y [])) =
      some (cfg M g (some true) [] (x.reverse ++ y) []) := by
  induction x generalizing y with
  | nil => exact copyEnd M g y
  | cons a x ih =>
    rw [List.length_cons, Function.iterate_succ_apply, copyStep, ih]
    simp

private theorem writeRun (y : List (Sym M)) (z : List C) :
    (tick M g)^[y.length + 1] (some (cfg M g (some true) [] y z)) =
      some (cfg M g none [] [] (y.reverse.map g ++ z)) := by
  induction y generalizing z with
  | nil =>
    apply congrArg some
    refine eq_cfg M g rfl rfl ?_
    rintro (j | (_ | _)) <;> rfl
  | cons a y ih =>
    rw [List.length_cons, Function.iterate_succ_apply, writeStep, ih]
    simp

private theorem enter (x : List (M.Γ M.k₀)) :
    (core M C).liftCfg (initList M x) = initList (machine M g) x := by
  refine eq_cfg M g rfl rfl ?_
  rintro (k | b)
  · change (core M C).liftStacks _ ((core M C).slot k) = _
    rw [ConeComposition.Phase.at_slot]
    erw [List.map_id]
    by_cases he : k = M.k₀
    · subst k
      simp [machine, initList]
      rfl
    · simp [machine, initList, he]
      rfl
  · exact (core M C).outside _ (j := .inr b) (by simp [core])

private theorem switch (x : List (Sym M)) :
    (core M C).liftCfg (haltList M x) = cfg M g (some false) x [] [] := by
  refine eq_cfg M g rfl rfl ?_
  rintro (k | b)
  · change (core M C).liftStacks _ ((core M C).slot k) = (haltList M x).stk k
    rw [ConeComposition.Phase.at_slot]
    exact List.map_id _
  · cases b <;> exact (core M C).outside (haltList M x).stk (j := .inr _) (by simp [core])

private theorem finish (y : List C) :
    cfg M g none [] [] y = haltList (machine M g) y := by
  refine eq_cfg M g rfl rfl ?_
  rintro (k | (_ | _))
  · by_cases he : k = M.k₁
    · subst k
      simp [cfg, machine, haltList]
      rfl
    · simp [cfg, machine, haltList, he]
      rfl
  all_goals rfl

private theorem run (x : List (M.Γ M.k₀)) (y : List (Sym M)) (n : ℕ)
    (h : (flip bind M.step)^[n] (some (initList M x)) = some (haltList M y)) :
    (tick M g)^[(y.length + 1) + (y.length + 1) + n]
      (some (initList (machine M g) x)) = some (haltList (machine M g) (y.map g)) := by
  have hm := (core M C).run (program M g) (fun _ => rfl) n _ _ h
  have ht := writeRun M g y.reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at ht
  erw [Function.iterate_add_apply, ← enter, hm, switch, Function.iterate_add_apply,
    copyRun, List.append_nil, ht, finish]
  rfl

end
end OutputBridge

open OutputBridge

/-- Applying any letter map to the output of a polynomial time machine takes polynomial
time and preserves the finiteness of all stack alphabets. -/
theorem postMap {A B C : Type} [Finite C] (g : B → C) {f : List A → List B}
    (M : TM2ComputableInPolyTime id id f) (hM : ∀ k, Finite (M.tm.Γ k)) :
    ∃ T : TM2ComputableInPolyTime id id (fun w : List A => (f w).map g),
      ∀ k, Finite (T.tm.Γ k) := by
  let _ := hM M.tm.k₁
  let _ := Fintype.ofFinite (M.tm.Γ M.tm.k₁)
  let j := g ∘ M.outputAlphabet
  let p := Polynomial.X + Polynomial.C (ConeComposition.capacity M.tm) * M.time + 1
  refine ⟨{ tm := machine M.tm j
            inputAlphabet := M.inputAlphabet
            outputAlphabet := Equiv.refl _
            time := p + p + M.time
            outputsFun := fun w => ?_ }, ?_⟩
  · let x := w.map M.inputAlphabet.invFun
    let y := (f w).map M.outputAlphabet.invFun
    have h := M.outputsFun w
    have hs : h.steps ≤ M.time.eval w.length := h.steps_le_m
    have hr := run M.tm j x y h.steps h.evals_in_steps
    have hy : y.map j = (f w).map g := by
      simp [y, j, List.map_map, Function.comp_def]
    have hw := ConeComposition.output_bound h.steps x y h.evals_in_steps
    have hlen : x.length = w.length := List.length_map _
    have hb := Nat.mul_le_mul_left (ConeComposition.capacity M.tm) hs
    change TM2OutputsInTime (machine M.tm j) x (some (((f w).map g).map id))
      ((p + p + M.time).eval w.length)
    erw [List.map_id, ← hy]
    refine ⟨⟨_, hr⟩, ?_⟩
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_X]
    omega
  · rintro (k | (_ | _))
    · exact hM k
    · exact hM _
    exact inferInstanceAs (Finite C)

/-- A binary output program can use the incidence alphabet internally and emit
ordinary bits at the output of its polynomial time machine. -/
theorem Cook.Write.bits {f : List Bool → List Bool}
    (h : Cook.Write Cook.root (fun w => (f w).map some)) :
    ∃ T : TM2ComputableInPolyTime id id f, ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨M, hm⟩ := h.machine
  have he : (fun w => ((f w).map some).map (fun x => x.getD false)) = f := by
    funext w
    rw [List.map_map]
    exact List.map_id _
  have ht := postMap (fun x => x.getD false) M hm
  rwa [he] at ht

end NeuralCodes
