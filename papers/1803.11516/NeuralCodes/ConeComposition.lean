module

public import NeuralCodes.ConeMachine
public import Mathlib.Data.Fintype.Sum

/-!
# Postcomposition by the cone reductions

A machine computing a reduction to the list of faces can feed its result directly to the
machine of the cone reductions in Theorems 4.3 and 5.18. Its output stack serves as the input
and output stack of the cone machine. The latter has two auxiliary stacks of its own. The
polynomial time bound uses the maximum number of pushes in one instruction of the first
machine, which bounds the growth of the output stack in one step.
-/

@[expose] public section

open Turing Turing.TM2 Turing.TM2.Stmt

namespace NeuralCodes
namespace ConeComposition

noncomputable section

/-- How one phase of a composite machine uses the stacks and registers. -/
structure Phase (A : FinTM2) {K : Type} (Γ : K → Type) (Λ σ : Type) where
  slot : A.K → K
  inj : Function.Injective slot
  alphabet : ∀ k, A.Γ k ≃ Γ (slot k)
  label : A.Λ → Λ
  stop : Option Λ
  store : A.σ → σ
  read : σ → A.σ
  read_store : ∀ x, read (store x) = x

namespace Phase

variable {A : FinTM2} {K : Type} {Γ : K → Type} {Λ σ : Type}
    (P : Phase A Γ Λ σ)

/-- Translate a statement by replacing each access to a stack or register, and
substituting a jump for `halt` if the next phase has an entry label. -/
def translate : A.Stmt → Stmt Γ Λ σ
  | push k f q => push (P.slot k) (fun v => P.alphabet k (f (P.read v))) (translate q)
  | peek k f q => peek (P.slot k) (fun v x =>
      P.store (f (P.read v) (x.map (P.alphabet k).symm))) (translate q)
  | pop k f q => pop (P.slot k) (fun v x =>
      P.store (f (P.read v) (x.map (P.alphabet k).symm))) (translate q)
  | load f q => load (fun v => P.store (f (P.read v))) (translate q)
  | branch f p q => branch (fun v => f (P.read v)) (translate p) (translate q)
  | goto f => goto (fun v => P.label (f (P.read v)))
  | halt => match P.stop with | none => halt | some l => goto (fun _ => l)

def liftStacks (S : ∀ k, List (A.Γ k)) (j : K) : List (Γ j) := by
  classical
  exact if h : ∃ k, P.slot k = j then h.choose_spec ▸ (S h.choose).map (P.alphabet h.choose)
    else []

theorem at_slot (S : ∀ k, List (A.Γ k)) (k : A.K) :
    P.liftStacks S (P.slot k) = (S k).map (P.alphabet k) := by
  have h : ∃ i, P.slot i = P.slot k := ⟨k, rfl⟩
  unfold liftStacks
  rw [dite_eq_left h]
  have aux : ∀ (i : A.K) (e : P.slot i = P.slot k),
      (e ▸ (S i).map (P.alphabet i) : List (Γ (P.slot k))) = (S k).map (P.alphabet k) := by
    intro i e
    obtain rfl := P.inj e
    rfl
  exact aux h.choose h.choose_spec

theorem outside (S : ∀ k, List (A.Γ k)) {j : K} (h : ¬∃ k, P.slot k = j) :
    P.liftStacks S j = [] := dite_eq_right h

def liftCfg (c : A.Cfg) : Cfg Γ Λ σ where
  l := match c.l with
    | none => P.stop
    | some l => some (P.label l)
  var := P.store c.var
  stk := P.liftStacks c.stk

variable [DecidableEq K]

theorem stacks_update (S : ∀ k, List (A.Γ k)) (k : A.K) (w : List (A.Γ k)) :
    P.liftStacks (Function.update S k w) =
      Function.update (P.liftStacks S) (P.slot k) (w.map (P.alphabet k)) := by
  funext j
  by_cases h : ∃ i, P.slot i = j
  · obtain ⟨i, rfl⟩ := h
    by_cases e : i = k
    · subst i
      rw [at_slot, Function.update_self, Function.update_self]
    rw [at_slot, Function.update_of_ne e, Function.update_of_ne (P.inj.ne e), at_slot]
  · rw [outside _ _ h, Function.update_of_ne (show j ≠ P.slot k from fun e => h ⟨k, e.symm⟩),
      outside _ _ h]

private theorem head {α β : Type} (l : List α) (e : α ≃ β) :
    (l.map e).head?.map e.symm = l.head? := by
  cases l <;> simp

private theorem tail {α β : Type} (l : List α) (e : α ≃ β) :
    (l.map e).tail = l.tail.map e := by
  cases l <;> rfl

theorem stepAux_translate (q : A.Stmt) (v : A.σ) (S : ∀ k, List (A.Γ k)) :
    stepAux (P.translate q) (P.store v) (P.liftStacks S) = P.liftCfg (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    rw [translate, stepAux, P.read_store, at_slot, stepAux, ← ih, stacks_update, List.map_cons]
  | pop k f q ih =>
    rw [translate, stepAux, P.read_store, at_slot, head, tail, stepAux, ← ih, stacks_update]
  | peek k f q ih =>
    rw [translate, stepAux, P.read_store, at_slot, head, stepAux, ih]
  | load f q ih =>
    rw [translate, stepAux, P.read_store, stepAux, ih]
  | branch f p q ihp ihq =>
    rw [translate, stepAux, P.read_store, stepAux]
    cases f v
    · exact ihq _ _
    · exact ihp _ _
  | goto f =>
    rw [translate, stepAux, P.read_store, stepAux]
    rfl
  | halt =>
    rw [translate, stepAux]
    unfold liftCfg
    dsimp only
    cases P.stop <;> rfl

theorem run (M : Λ → Stmt Γ Λ σ) (hm : ∀ l, M (P.label l) = P.translate (A.m l))
    (n : ℕ) (c d : A.Cfg) (h : (flip bind A.step)^[n] (some c) = some d) :
    (flip bind (step M))^[n] (some (P.liftCfg c)) = some (P.liftCfg d) := by
  induction n generalizing c with
  | zero =>
    have := Option.some.inj h
    rw [this]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨_ | l, v, S⟩ := c
    · have hnone : (flip bind A.step)^[n] none = none :=
        Function.iterate_fixed (f := flip bind A.step) (x := none) rfl n
      exact absurd (hnone.symm.trans h) (by simp)
    · change (flip bind (step M))^[n] (some (stepAux (M (P.label l)) _ _)) = _
      erw [hm, P.stepAux_translate (A.m l) v S]
      exact ih _ h

end Phase

section Length

variable {A : FinTM2}

def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | push _ _ q => pushes q + 1
  | peek _ _ q | pop _ _ q | load _ q => pushes q
  | branch _ p q => max (pushes p) (pushes q)
  | goto _ | halt => 0

private theorem push_bound (q : Stmt A.Γ A.Λ A.σ) (v : A.σ)
    (S : ∀ k, List (A.Γ k)) (k : A.K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push j f q ih =>
    rw [stepAux, pushes]
    apply le_trans (ih _ _)
    by_cases h : k = j
    · subst k
      rw [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | pop j f q ih =>
    rw [stepAux, pushes]
    apply le_trans (ih _ _)
    by_cases h : k = j
    · subst k
      rw [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | peek j f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q ihp ihq =>
    rw [stepAux, pushes]
    cases f v
    · exact (ihq _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ihp _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => exact le_rfl

/-- An upper bound for the growth of any one stack during one step. -/
def capacity (A : FinTM2) : ℕ :=
  letI := A.ΛFin
  Finset.univ.sup fun l => pushes (A.m l)

private theorem length_bound (n : ℕ) (c d : A.Cfg)
    (h : (flip bind A.step)^[n] (some c) = some d) (k : A.K) :
    (d.stk k).length ≤ (c.stk k).length + capacity A * n := by
  induction n generalizing c with
  | zero =>
    rw [Option.some.inj h, Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨_ | l, v, S⟩ := c
    · have hnone : (flip bind A.step)^[n] none = none :=
        Function.iterate_fixed (f := flip bind A.step) (x := none) rfl n
      exact absurd (hnone.symm.trans h) (by simp)
    · let inst := A.ΛFin
      have hl : pushes (A.m l) ≤ capacity A := Finset.le_sup
        (f := fun i => pushes (A.m i)) (Finset.mem_univ l)
      have hs := (push_bound (A.m l) v S k).trans (Nat.add_le_add_left hl _)
      refine (ih (stepAux (A.m l) v S) h).trans ?_
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]
      exact Nat.add_le_add_right hs _

theorem output_bound (n : ℕ) (x : List (A.Γ A.k₀)) (y : List (A.Γ A.k₁))
    (h : (flip bind A.step)^[n] (some (initList A x)) = some (haltList A y)) :
    y.length ≤ x.length + capacity A * n := by
  have h₀ : ((initList A x).stk A.k₁).length ≤ x.length := by
    suffices ∀ k, ((initList A x).stk k).length ≤ x.length from this _
    intro k
    by_cases e : k = A.k₀
    · subst k
      simp [initList]
    · simp [initList, e]
  have h₁ : (haltList A y).stk A.k₁ = y := by simp [haltList]
  exact (h₁ ▸ length_bound n _ _ h A.k₁ : y.length ≤ _).trans (Nat.add_le_add_right h₀ _)

end Length

section Composite

variable (A : FinTM2)

abbrev Reg := A.σ × Option (Option Bool)
abbrev Label := A.Λ ⊕ Option Bool

def Alphabet : A.K ⊕ Bool → Type
  | .inl k => A.Γ k
  | .inr _ => Option Bool

def initial : Phase A (Alphabet A) (Label A) (Reg A) where
  slot := Sum.inl
  inj := Sum.inl_injective
  alphabet _ := Equiv.refl _
  label := Sum.inl
  stop := some (.inr none)
  store x := (x, none)
  read := Prod.fst
  read_store _ := rfl

def coneSlot : Option Bool → A.K ⊕ Bool
  | none => .inl A.k₁
  | some b => .inr b

variable (e : A.Γ A.k₁ ≃ Option Bool)

def finalPhase : Phase coneMachine (Alphabet A) (Label A) (Reg A) where
  slot := coneSlot A
  inj := by
    rintro (_ | b) (_ | c) h <;> simp_all [coneSlot] <;> rfl
  alphabet
    | none => e.symm
    | some _ => Equiv.refl _
  label := Sum.inr
  stop := none
  store x := (A.initialState, x)
  read := Prod.snd
  read_store _ := rfl

def compositeProgram : Label A → Stmt (Alphabet A) (Label A) (Reg A)
  | .inl l => (initial A).translate (A.m l)
  | .inr l => (finalPhase A e).translate (coneMachine.m l)

def composite : FinTM2 :=
  letI := A.kFin
  letI := A.ΛFin
  letI := A.σFin
  { K := A.K ⊕ Bool
    k₀ := .inl A.k₀
    k₁ := .inl A.k₁
    Γ := Alphabet A
    Λ := Label A
    main := .inl A.main
    σ := Reg A
    initialState := (A.initialState, none)
    Γk₀Fin := A.Γk₀Fin
    m := compositeProgram A e }

def single {K : Type} [DecidableEq K] (Γ : K → Type) (k : K) (w : List (Γ k))
    (j : K) : List (Γ j) :=
  if h : j = k then by rw [h]; exact w else []

theorem lift_single {B : FinTM2} {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} (P : Phase B Γ Λ σ) (k : B.K) (w : List (B.Γ k)) :
    P.liftStacks (single B.Γ k w) = single Γ (P.slot k) (w.map (P.alphabet k)) := by
  funext j
  by_cases h : ∃ i, P.slot i = j
  · obtain ⟨i, rfl⟩ := h
    rw [Phase.at_slot]
    by_cases hi : i = k
    · subst i
      simp [single]
    · simp [single, hi, P.inj.ne hi]
  · rw [Phase.outside _ _ h]
    simp [single, show j ≠ P.slot k from fun e => h ⟨k, e.symm⟩]

private theorem init_composite (w : List (A.Γ A.k₀)) :
    (initial A).liftCfg (initList A w) = initList (composite A e) w := by
  apply congrArg (fun s => TM2.Cfg.mk (Γ := Alphabet A) (Λ := Label A) (σ := Reg A)
    (some (.inl A.main)) (A.initialState, none) s)
  change (initial A).liftStacks (single A.Γ _ w) = single (Alphabet A) (.inl A.k₀) w
  erw [lift_single]
  change single (Alphabet A) (.inl A.k₀) (w.map id) = _
  erw [List.map_id]

private theorem switch (w : List (Option Bool)) :
    (initial A).liftCfg (haltList A (w.map e.invFun)) =
      (finalPhase A e).liftCfg (initList coneMachine w) := by
  apply congrArg (fun s => TM2.Cfg.mk (Γ := Alphabet A) (Λ := Label A) (σ := Reg A)
    (some (.inr none)) (A.initialState, none) s)
  change (initial A).liftStacks (single A.Γ A.k₁ (w.map e.invFun)) =
    (finalPhase A e).liftStacks (single coneMachine.Γ coneMachine.k₀ w)
  erw [lift_single, lift_single]
  change single (Alphabet A) (.inl A.k₁) ((w.map e.invFun).map id) = _
  erw [List.map_id]
  rfl

private theorem halt_composite (w : List (Option Bool)) :
    (finalPhase A e).liftCfg (haltList coneMachine w) =
      haltList (composite A e) (w.map e.invFun) := by
  apply congrArg (fun s => TM2.Cfg.mk (Γ := Alphabet A) (Λ := Label A) (σ := Reg A)
    none (A.initialState, none) s)
  change (finalPhase A e).liftStacks (single coneMachine.Γ coneMachine.k₁ w) =
    single (Alphabet A) (.inl A.k₁) (w.map e.invFun)
  erw [lift_single]
  rfl

theorem run_composite (x : List (A.Γ A.k₀)) (w : List (Option Bool)) (n : ℕ)
    (h : (flip bind A.step)^[n] (some (initList A x)) =
      some (haltList A (w.map e.invFun))) :
    (flip bind (composite A e).step)^[3 * w.length + 3 + n]
      (some (initList (composite A e) x)) =
      some (haltList (composite A e) ((coneTape w).map e.invFun)) := by
  have h₁ := (initial A).run (compositeProgram A e) (fun _ => rfl) _ _ _ h
  have h₂ := (finalPhase A e).run (compositeProgram A e) (fun _ => rfl) _ _ _
    (coneMachine_run w)
  erw [Function.iterate_add_apply, ← init_composite A e, h₁, switch, h₂, halt_composite]
  rfl

/-- The time bound as a function of the time polynomial of the first phase. -/
def timeBound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 3 * (Polynomial.X + Polynomial.C (capacity A) * p) + Polynomial.C 3 + p

def execute (x : List (A.Γ A.k₀)) (w : List (Option Bool)) (p : Polynomial ℕ)
    (h : TM2OutputsInTime A x (some (w.map e.invFun)) (p.eval x.length)) :
    TM2OutputsInTime (composite A e) x (some ((coneTape w).map e.invFun))
      ((timeBound A p).eval x.length) where
  steps := 3 * w.length + 3 + h.steps
  evals_in_steps := run_composite A e x w h.steps h.evals_in_steps
  steps_le_m := by
    have hw := output_bound h.steps x (w.map e.invFun) h.evals_in_steps
    rw [List.length_map] at hw
    have hs := h.steps_le_m
    have hle := Nat.mul_le_mul_left (capacity A) hs
    simp only [timeBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    omega

end Composite
end
end ConeComposition

open ConeComposition

variable {α β : Type} {ea : α → List β} {f : α → List (Option Bool)}

/-- Postcomposing a polynomial time algorithm with the cone tape transformation
of Theorems 4.3 and 5.18 of arXiv:1803.11516 takes polynomial time. -/
noncomputable def postCone (M : TM2ComputableInPolyTime ea id f) :
    TM2ComputableInPolyTime ea id (fun x => coneTape (f x)) where
  tm := composite M.tm M.outputAlphabet
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := timeBound M.tm M.time
  outputsFun x := by
    have h := M.outputsFun x
    have hs : ((ea x).map M.inputAlphabet.invFun).length = (ea x).length :=
      List.length_map _
    have t := execute M.tm M.outputAlphabet ((ea x).map M.inputAlphabet.invFun) (f x) M.time
    rw [hs] at t
    exact t h

/-- Postcomposition in the cone reductions preserves finiteness of every stack alphabet. -/
theorem postCone_finite (M : TM2ComputableInPolyTime ea id f)
    (h : ∀ k, Finite (M.tm.Γ k)) : ∀ k, Finite ((postCone M).tm.Γ k) := by
  rintro (k | b)
  · exact h k
  · exact inferInstanceAs (Finite (Option Bool))

end NeuralCodes
