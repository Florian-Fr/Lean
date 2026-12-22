module

public import NeuralCodes.Checker

/-!
# Guessing certificates with a synchronous stack machine

The machine moves the input to a spare stack, pushes a certificate in reverse order,
inserts a delimiter and restores the input above it. The deterministic checker can then
read the joint word directly from its designated stack. A successful run using a
certificate of length `m` for an input of length `n` spends `2n + m + 3` steps preparing
the word. Soundness holds for every sequence of choices, including those that continue
guessing indefinitely.
-/

@[expose] public section

namespace NeuralCodes.Cook

namespace Guess

variable {A K S : Type} [DecidableEq K] (M : Checker A K S)

abbrev Control (S : Type) := Option Bool ⊕ S
private abbrev Cfg (A K S : Type) := Control S × (Option K → List A)

def assign {B : Type} (spare : B) (xs : K → B) : Option K → B
  | none => spare
  | some k => xs k

def setup (phase choice : Option Bool) (left right : Option A) :
    Control S × Stack.Op A × Stack.Op A :=
  match phase with
  | none =>
    match right with
    | some a => (.inl none, .push a, .pop)
    | none => (.inl (some false), .stay, .stay)
  | some false =>
    match choice with
    | some b => (.inl (some false), .stay, .push (M.symbol (some b)))
    | none => (.inl (some true), .stay, .push (M.symbol none))
  | some true =>
    match left with
    | some a => (.inl (some true), .pop, .push a)
    | none => (.inr M.start, .stay, .stay)

/-- Run the checker after guessing a certificate. One extra stack holds the reversed
input. Choices are bits of the certificate or a stop instruction. -/
def machine : NMachine A (Option K) (Control S) (Option Bool) where
  input := some M.input
  symbol := fun b => M.symbol (some b)
  start := .inl none
  accept
    | .inl _ => False
    | .inr s => M.accept s
  step
    | .inl p, d, v =>
      let t := setup M p d (v none) (v (some M.input))
      (t.1, assign t.2.1 (fun k => if k = M.input then t.2.2 else .stay))
    | .inr s, _, v =>
      let t := M.step s (fun k => v (some k))
      (.inr t.1, assign .stay t.2)

private def data (w : List Bool) : List A := w.map fun b => M.symbol (some b)
private def suffix (z : List Bool) : List A := M.symbol none :: data M z

private def cfg (p : Control S) (a b : List A) : Cfg A K S :=
  (p, assign a (Stack.single M.input b))

private def sim (c : S × (K → List A)) : Cfg A K S := (.inr c.1, assign [] c.2)

private theorem start_eq (w : List Bool) (d : ℕ → Option Bool) :
    (machine M).run w d 0 = cfg M (.inl none) [] (data M w) := by
  refine Prod.ext rfl ?_
  funext k
  cases k <;> simp [NMachine.run, machine, cfg, Stack.single, assign, data]

private theorem begin_sim (w z : List Bool) :
    cfg M (.inr M.start) [] (data M w ++ suffix M z) =
      sim (M.run (joint w z) 0) := by
  simp [cfg, sim, Checker.run, data, suffix, joint, Function.comp_def]

private theorem prepare (p d : Option Bool) (a b : List A) :
    (machine M).tick d (cfg M (.inl p) a b) =
      let t := setup M p d a.head? b.head?
      cfg M t.1 (t.2.1.act a) (t.2.2.act b) := by
  apply Prod.ext
  · simp [NMachine.tick, machine, cfg, assign, Stack.single]
  · funext k
    cases k with
    | none => simp [NMachine.tick, machine, cfg, assign, Stack.single]
    | some k =>
      by_cases hk : k = M.input <;>
        simp [NMachine.tick, machine, cfg, assign, Stack.single, hk, Stack.Op.act]

private theorem simulate (u : Tape) (t : ℕ) (d : Option Bool) :
    (machine M).tick d (sim (M.run u t)) = sim (M.run u (t + 1)) := by
  rw [Checker.run, Checker.run, Function.iterate_succ_apply']
  refine Prod.ext rfl ?_
  funext k
  cases k <;> rfl

variable (w : List Bool)

private inductive Good : Cfg A K S → Prop
  | save (a b : List A) (h : a.reverse ++ b = data M w) : Good (cfg M (.inl none) a b)
  | guess (z : List Bool) :
      Good (cfg M (.inl (some false)) (data M w).reverse (data M z))
  | restore (a b : List A) (z : List Bool) (h : a.reverse ++ b = data M w) :
      Good (cfg M (.inl (some true)) a (b ++ suffix M z))
  | check (z : List Bool) (t : ℕ) : Good (sim (M.run (joint w z) t))

private theorem good_tick {c : Cfg A K S} (hc : Good M w c) (d : Option Bool) :
    Good M w ((machine M).tick d c) := by
  cases hc with
  | save a b h =>
    rw [prepare]
    cases b with
    | nil =>
      have ha : a = (data M w).reverse := by rw [← h]; simp
      rw [ha]
      exact Good.guess []
    | cons x b =>
      exact Good.save (x :: a) b (by simpa using h)
  | guess z =>
    rw [prepare]
    cases d with
    | none => exact Good.restore (data M w).reverse [] z (by simp)
    | some b => exact Good.guess (b :: z)
  | restore a b z h =>
    rw [prepare]
    cases a with
    | nil =>
      have hb : b = data M w := by simpa using h
      subst b
      change Good M w (cfg M (.inr M.start) [] (data M w ++ suffix M z))
      rw [begin_sim]
      exact Good.check z 0
    | cons x a => exact Good.restore a (x :: b) z (by simpa using h)
  | check z t =>
    rw [simulate]
    exact Good.check z (t + 1)

private theorem good_run (d : ℕ → Option Bool) (t : ℕ) :
    Good M w ((machine M).run w d t) := by
  induction t with
  | zero =>
    rw [start_eq]
    exact Good.save [] (data M w) rfl
  | succ t ih =>
    rw [NMachine.run]
    exact good_tick M w ih _

private theorem sound_cfg {c : Cfg A K S} (hc : Good M w c) (ha : (machine M).accept c.1) :
    ∃ z t, M.accept (M.run (joint w z) t).1 := by
  cases hc with
  | check z t => exact ⟨z, t, ha⟩
  | _ => exact False.elim ha

/-- Acceptance always yields some finite certificate accepted by the checker. -/
theorem sound {n : ℕ} (ha : (machine M).Accepts w n) :
    ∃ z t, M.accept (M.run (joint w z) t).1 := by
  obtain ⟨d, hd⟩ := ha
  exact sound_cfg M w (good_run M w d n) hd

private def Reach (n : ℕ) (c : Cfg A K S) : Prop :=
  ∃ d : ℕ → Option Bool, (machine M).run w d n = c

private theorem reach_start : Reach M w 0 (cfg M (.inl none) [] (data M w)) :=
  ⟨fun _ => none, start_eq M w _⟩

variable {M w}

private theorem Reach.tick {n : ℕ} {c : Cfg A K S} (h : Reach M w n c) (b : Option Bool) :
    Reach M w (n + 1) ((machine M).tick b c) := by
  obtain ⟨d, rfl⟩ := h
  let e : ℕ → Option Bool := fun i => if i = n then b else d i
  have he (t : ℕ) (ht : t ≤ n) : (machine M).run w e t = (machine M).run w d t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [NMachine.run, NMachine.run, ih (by omega),
        show e t = d t by simp [e, show t ≠ n by omega]]
  exact ⟨e, by rw [NMachine.run, he n le_rfl, show e n = b by simp [e]]⟩

private theorem Reach.save {n : ℕ} {a b : List A} (h : Reach M w n (cfg M (.inl none) a b)) :
    Reach M w (n + b.length + 1) (cfg M (.inl (some false)) (b.reverse ++ a) []) := by
  induction b generalizing a n with
  | nil =>
    have h' := h.tick none
    rw [prepare] at h'
    exact h'
  | cons y b ih =>
    have h' := h.tick none
    rw [prepare] at h'
    have e := ih (a := y :: a) h'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e

private theorem Reach.guess {n : ℕ} {a : List A} (z : List Bool)
    (h : Reach M w n (cfg M (.inl (some false)) a [])) :
    Reach M w (n + z.length) (cfg M (.inl (some false)) a (data M z)) := by
  induction z with
  | nil => exact h
  | cons y z ih =>
    have h' := ih.tick (some y)
    rw [prepare] at h'
    rw [List.length_cons, ← Nat.add_assoc]
    exact h'

private theorem Reach.restore {n : ℕ} {a b : List A} (h :
    Reach M w n (cfg M (.inl (some true)) a b)) :
    Reach M w (n + a.length + 1) (cfg M (.inr M.start) [] (a.reverse ++ b)) := by
  induction a generalizing b n with
  | nil =>
    have h' := h.tick none
    rw [prepare] at h'
    exact h'
  | cons y a ih =>
    have h' := h.tick none
    rw [prepare] at h'
    have e := ih (b := y :: b) h'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e

variable (M w)

private theorem reach_run (z : List Bool) (t : ℕ) :
    Reach M w (2 * w.length + z.length + 3 + t) (sim (M.run (joint w z) t)) := by
  induction t with
  | zero =>
    have hs := (reach_start M w).save
    rw [List.append_nil] at hs
    have hg := (hs.guess z).tick none
    rw [prepare] at hg
    have hr : Reach M w _ (cfg M (.inl (some true)) (data M w).reverse (suffix M z)) := hg
    have he := hr.restore
    rw [List.length_reverse, List.reverse_reverse, begin_sim] at he
    have hl : (data M w).length = w.length := by simp [data]
    rw [hl] at he
    convert he using 1
    omega
  | succ t ih =>
    have h' := ih.tick none
    rw [simulate] at h'
    exact h'

/-- Every certificate and accepting run gives an accepting choice sequence with
preparation cost twice the input length plus the certificate length plus three. -/
theorem complete (z : List Bool) (t : ℕ) (ha : M.accept (M.run (joint w z) t).1) :
    (machine M).Accepts w (2 * w.length + z.length + 3 + t) := by
  obtain ⟨d, hd⟩ := reach_run M w z t
  refine ⟨d, ?_⟩
  rw [hd]
  exact ha

end Guess

open Polynomial

private theorem monotone_eval_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using Nat.add_le_add hp hq
  | monomial i c =>
    rw [eval_monomial, eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h i)

/-- A polynomial deterministic checker with polynomially short certificates gives a
nondeterministic finite-stack recognizer with a polynomial bound on successful runs. -/
theorem checked_inStackNP {L : List Bool → Prop} {f : Tape → Bool} (h : Checked f)
    (p : Polynomial ℕ) (hs : ∀ w z, f (joint w z) = true → L w)
    (hc : ∀ w, L w → ∃ z : List Bool, z.length ≤ p.eval w.length ∧ f (joint w z) = true) :
    InStackNP L := by
  obtain ⟨A, K, S, _, _, _, _, M, q, hsound, hcomplete⟩ := h
  let r := C 2 * X + p + C 3 + q.comp (X + (p + C 1))
  refine ⟨A, Option K, Guess.Control S, Option Bool, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Guess.machine M, r, ?_, ?_⟩
  · intro w n hn
    obtain ⟨z, t, ht⟩ := Guess.sound M w hn
    exact hs w z (hsound _ _ ht)
  · intro w hw
    obtain ⟨z, hz, he⟩ := hc w hw
    obtain ⟨t, ht, ha⟩ := hcomplete (joint w z) he
    refine ⟨_, ?_, Guess.complete M w z t ha⟩
    simp only [r, eval_add, eval_mul, eval_C, eval_X, eval_comp]
    refine Nat.add_le_add (by omega) (ht.trans (monotone_eval_nat _ ?_))
    simp only [joint, List.length_append, List.length_cons, List.length_map]
    omega

end NeuralCodes.Cook
