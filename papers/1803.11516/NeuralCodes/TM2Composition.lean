module

public import NeuralCodes.ConeComposition

/-!
# Composing polynomial time reductions

The second machine starts at the final configuration of the first, with the intermediate
word already in its input stack. Relabelling stack symbols lets the machines share that
stack even when they use different representations of the common alphabet. The composite
runs for the sum of the two durations. A bound on the intermediate length turns that sum
into a polynomial bound in the original input length.
-/

@[expose] public section

open Turing Turing.TM2 Turing.TM2.Stmt

namespace NeuralCodes

namespace TM2Composition

open ConeComposition (Phase single lift_single capacity output_bound)

noncomputable section

variable (A B : FinTM2)

private abbrev Reg := A.σ × B.σ
private abbrev Label := A.Λ ⊕ B.Λ

private def Alphabet : A.K ⊕ B.K → Type
  | .inl k => A.Γ k
  | .inr k => B.Γ k

private def left : Phase A (Alphabet A B) (Label A B) (Reg A B) where
  slot := Sum.inl
  inj := Sum.inl_injective
  alphabet _ := Equiv.refl _
  label := Sum.inl
  stop := some (.inr B.main)
  store x := (x, B.initialState)
  read := Prod.fst
  read_store _ := rfl

variable (e : B.Γ B.k₀ ≃ A.Γ A.k₁)

/-- The input stack of the second machine shares a slot with the first machine's
output. Every other stack retains its original alphabet. -/
private def slot (k : B.K) : Σ j, B.Γ k ≃ Alphabet A B j :=
  if h : k = B.k₀ then ⟨.inl A.k₁, h.symm ▸ e⟩ else ⟨.inr k, Equiv.refl _⟩

private theorem slot_entry : slot A B e B.k₀ = ⟨.inl A.k₁, e⟩ := by
  unfold slot
  rw [dite_eq_left rfl]

private def right : Phase B (Alphabet A B) (Label A B) (Reg A B) where
  slot k := (slot A B e k).1
  inj := by
    intro i j h
    by_cases hi : i = B.k₀ <;> by_cases hj : j = B.k₀ <;> simp_all [slot]
  alphabet k := (slot A B e k).2
  label := Sum.inr
  stop := none
  store x := (A.initialState, x)
  read := Prod.snd
  read_store _ := rfl

private def program : Label A B → Stmt (Alphabet A B) (Label A B) (Reg A B)
  | .inl l => (left A B).translate (A.m l)
  | .inr l => (right A B e).translate (B.m l)

private def machine : FinTM2 :=
  letI := A.kFin
  letI := A.ΛFin
  letI := A.σFin
  letI := B.kFin
  letI := B.ΛFin
  letI := B.σFin
  { K := A.K ⊕ B.K
    k₀ := .inl A.k₀
    k₁ := (right A B e).slot B.k₁
    Γ := Alphabet A B
    Λ := Label A B
    main := .inl A.main
    σ := Reg A B
    initialState := (A.initialState, B.initialState)
    Γk₀Fin := A.Γk₀Fin
    m := program A B e }

private theorem init (x : List (A.Γ A.k₀)) :
    (left A B).liftCfg (initList A x) = initList (machine A B e) x := by
  apply congrArg (fun s => TM2.Cfg.mk (Γ := Alphabet A B) (Λ := Label A B) (σ := Reg A B)
    (some (.inl A.main)) (A.initialState, B.initialState) s)
  change (left A B).liftStacks (single A.Γ _ x) = single (Alphabet A B) (.inl A.k₀) x
  erw [lift_single]
  change single (Alphabet A B) (.inl A.k₀) (x.map id) = _
  erw [List.map_id]

private theorem switch (w : List (B.Γ B.k₀)) :
    (left A B).liftCfg (haltList A (w.map e)) = (right A B e).liftCfg (initList B w) := by
  apply congrArg (fun s => TM2.Cfg.mk (Γ := Alphabet A B) (Λ := Label A B) (σ := Reg A B)
    (some (.inr B.main)) (A.initialState, B.initialState) s)
  change (left A B).liftStacks (single A.Γ A.k₁ (w.map e)) =
    (right A B e).liftStacks (single B.Γ B.k₀ w)
  erw [lift_single, lift_single]
  change single (Alphabet A B) (.inl A.k₁) ((w.map e).map id) =
    single (Alphabet A B) (slot A B e B.k₀).1 (w.map (slot A B e B.k₀).2)
  erw [List.map_id, slot_entry]
  rfl

private theorem finish (v : List (B.Γ B.k₁)) :
    (right A B e).liftCfg (haltList B v) =
      haltList (machine A B e) (v.map ((right A B e).alphabet B.k₁)) := by
  apply congrArg (fun s => TM2.Cfg.mk (Γ := Alphabet A B) (Λ := Label A B) (σ := Reg A B)
    none (A.initialState, B.initialState) s)
  exact lift_single (right A B e) B.k₁ v

private theorem run (x : List (A.Γ A.k₀)) (w : List (B.Γ B.k₀)) (v : List (B.Γ B.k₁))
    (n m : ℕ) (ha : (flip bind A.step)^[n] (some (initList A x)) =
      some (haltList A (w.map e)))
    (hb : (flip bind B.step)^[m] (some (initList B w)) = some (haltList B v)) :
    (flip bind (machine A B e).step)^[m + n] (some (initList (machine A B e) x)) =
      some (haltList (machine A B e) (v.map ((right A B e).alphabet B.k₁))) := by
  have h₁ := (left A B).run (program A B e) (fun _ => rfl) _ _ _ ha
  have h₂ := (right A B e).run (program A B e) (fun _ => rfl) _ _ _ hb
  erw [Function.iterate_add_apply, ← init A B e, h₁, switch, h₂, finish]
  rfl

open Polynomial

private theorem eval_le (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, eval_add]
    exact Nat.add_le_add hp hq
  | monomial n a =>
    rw [eval_monomial, eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

/-- Composition including the contribution of the first machine to the intermediate
word length. -/
def time (p q : Polynomial ℕ) := q.comp (X + C (capacity A) * p) + p

private def execute (x : List (A.Γ A.k₀)) (w : List (B.Γ B.k₀)) (v : List (B.Γ B.k₁))
    (p q : Polynomial ℕ)
    (ha : TM2OutputsInTime A x (some (w.map e)) (p.eval x.length))
    (hb : TM2OutputsInTime B w (some v) (q.eval w.length)) :
    TM2OutputsInTime (machine A B e) x (some (v.map ((right A B e).alphabet B.k₁)))
      ((time A p q).eval x.length) where
  steps := hb.steps + ha.steps
  evals_in_steps := run A B e x w v ha.steps hb.steps ha.evals_in_steps hb.evals_in_steps
  steps_le_m := by
    have hw := output_bound ha.steps x (w.map e) ha.evals_in_steps
    rw [List.length_map] at hw
    simp only [time, eval_add, eval_comp, eval_X, eval_C, eval_mul]
    apply Nat.add_le_add _ ha.steps_le_m
    exact hb.steps_le_m.trans (eval_le _ (hw.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha.steps_le_m) _)))

end
end TM2Composition

open TM2Composition

/-- Composition of word functions computed in polynomial time by machines with
finite stack alphabets, allowing the two controllers to encode the intermediate
alphabet differently. -/
theorem poly_comp {A B C : Type} {f : List A → List B} {g : List B → List C}
    (M : TM2ComputableInPolyTime id id f) (N : TM2ComputableInPolyTime id id g)
    (hM : ∀ k, Finite (M.tm.Γ k)) (hN : ∀ k, Finite (N.tm.Γ k)) :
    ∃ P : TM2ComputableInPolyTime id id (fun w => g (f w)), ∀ k, Finite (P.tm.Γ k) := by
  let e := N.inputAlphabet.trans M.outputAlphabet.symm
  let out := (right M.tm N.tm e).alphabet N.tm.k₁
  refine ⟨{ tm := machine M.tm N.tm e
            inputAlphabet := M.inputAlphabet
            outputAlphabet := out.symm.trans N.outputAlphabet
            time := time M.tm M.time N.time
            outputsFun := fun w => ?_ }, ?_⟩
  · have he : ((f w).map N.inputAlphabet.invFun).map e = (f w).map M.outputAlphabet.invFun := by
      simp [e, List.map_map, Function.comp_def]
    have ht := execute M.tm N.tm e (w.map M.inputAlphabet.invFun)
      ((f w).map N.inputAlphabet.invFun) ((g (f w)).map N.outputAlphabet.invFun)
      M.time N.time
    rw [he, List.length_map, List.length_map] at ht
    have hr := ht (M.outputsFun w) (N.outputsFun (f w))
    erw [List.map_map] at hr
    exact hr
  · rintro (k | k)
    · exact hM k
    · exact hN k

end NeuralCodes
