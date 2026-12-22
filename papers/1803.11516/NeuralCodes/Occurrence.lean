module

public import NeuralCodes.PadFormula
public import NeuralCodes.CursorAtoms
public import NeuralCodes.CursorLogic
public import NeuralCodes.CursorMove
public import NeuralCodes.DrivenScan
import Mathlib.Tactic.DeriveFintype

/-!
# Testing the occurrence of a signed variable

In the padded formula, a variable is addressed by the length of its suffix.
For an active clause a scan selects the indicated block, consuming one symbol from
the variable suffix per pair of ones. Exact exhaustion checks the index and the
remaining parity checks the sign. Inactive positions contain a fixed tautology.
-/

@[expose] public section

namespace NeuralCodes.Cook

open Stack Cert

namespace Occurrence

private inductive State
  | start
  | read (blocks : Fin 3) (odd : Bool)
  | done (odd : Bool)
  | fail
  deriving Fintype

private def step (k : Fin 3) (s : State) (a : Option Bool) (h : Option (Option Bool)) :
    State × Bool :=
  match s with
  | .start => (.read k false, false)
  | .fail => (.fail, false)
  | .done r => (.done r, false)
  | .read j r =>
    if j = 0 then
      if a = some true then
        if r then
          if h = none then (.fail, false) else (.read 0 false, true)
        else (.read 0 true, false)
      else (.done r, false)
    else if a = some true then (.read j r, false)
    else (.read ⟨j.val - 1, by omega⟩ r, false)

private def spec (b : Bool) (k : Fin 3) (s : State) (l y : Tape) : Prop :=
  match s with
  | .start => l ≠ [] ∧ entry l k = 2 * y.length + b.toNat
  | .fail => False
  | .done r => r = b ∧ y = []
  | .read j r => lead (skip^[j.val] l) + r.toNat = 2 * y.length + b.toNat

private def finish (b : Bool) (s : State) (h : Option (Option Bool)) : Prop :=
  match s with
  | .read _ r | .done r => r = b ∧ h = none
  | _ => False

private theorem end_eq (b r : Bool) (y : Tape) :
    r.toNat = 2 * y.length + b.toNat ↔ r = b ∧ y = [] := by
  cases b <;> cases r <;> cases y <;> simp; omega

private theorem finish_spec (b : Bool) (k : Fin 3) (s : State) (y : Tape) :
    spec b k s [] y ↔ finish b s y.head? := by
  have h : skip [] = [] := rfl
  cases s <;> simp [spec, finish, Function.iterate_fixed h, lead, end_eq]

private theorem step_spec (b : Bool) (k : Fin 3) (s : State) (a : Option Bool)
    (l y : Tape) :
    spec b k s (a :: l) y ↔
      let t := step k s a y.head?
      spec b k t.1 l (if t.2 then y.tail else y) := by
  cases s with
  | start => simp [step, spec, entry]
  | fail => rfl
  | done => rfl
  | read j r =>
    by_cases hj : j = 0
    · subst j
      rcases a with _ | (_ | _)
      · simp [step, spec, lead, end_eq]
      · simp [step, spec, lead, end_eq]
      cases r with
      | false => simp [step, spec, lead]
      | true =>
        cases y <;> cases b <;> simp [step, spec, lead] <;> omega
    · have hpos : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hskip : ∀ t, skip^[j.val] t = skip^[j.val - 1] (skip t) := by
        intro t
        conv => lhs; rw [show j.val = (j.val - 1).succ by omega]
        rw [Function.iterate_succ_apply]
      rcases a with _ | (_ | _) <;> simp [step, spec, hj, hskip, skip]

private theorem test_entry (b : Bool) (k : Fin 3) : Tests (fun _ => False)
    (fun x : Option Unit → Tape =>
      x none ≠ [] ∧ entry (x none) k = 2 * (x (some ())).length + b.toNat) :=
  tests_drive_invariant (I := Unit)
    (fun s a h => let t := step k s a (h ()); (t.1, fun _ => t.2)) .start
    (fun s l ys => spec b k s l (ys ())) (fun s h => finish b s (h ()))
    (fun s ys => finish_spec b k s (ys ()))
    (fun s a l ys => step_spec b k s a l (ys ()))

/-- The zero count and its residue suffice to decide the clause marker at the head. -/
private def profile (t : Tape) : Bool × Fin 3 × Bool :=
  (decide (0 < zeros t), Fin.ofNat 3 (zeros t), decide (live t))

private def bump : Option Bool → Bool × Fin 3 × Bool → Bool × Fin 3 × Bool
  | none, _ => (false, 0, false)
  | some true, (p, r, _) => (p, r, false)
  | some false, (p, r, _) => (true, r + 1, p && decide (r.val = 0))

private theorem profile_cons (a : Option Bool) (t : Tape) :
    profile (a :: t) = bump a (profile t) := by
  rcases a with _ | (_ | _) <;>
    simp [profile, bump, live, zeros, data, Fin.ext_iff, Fin.add_def]

private theorem test_live : Tests (fun _ => False) (fun x : Unit → Tape => live (x ())) := by
  let accept := fun s : Bool × Fin 3 × Bool => s.2.2
  let update := fun (s : Bool × Fin 3 × Bool → Bool) (r : Unit → Option (Option Bool)) =>
    match r () with
    | none => s
    | some a => s ∘ bump a
  have ht := tests_invariant accept update
    (fun s x => s (profile (x ())) = true) (by
      intro s x _
      dsimp only [update]
      cases x () with
      | nil => rfl
      | cons a l => rw [profile_cons]; rfl)
  exact ht.of_iff (fun _ => decide_eq_true_iff)

private theorem lead_le (t : Tape) : lead t ≤ t.length := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih => rcases a with _ | (_ | _) <;> simp [lead, ih]

private theorem skip_le (t : Tape) : (skip t).length ≤ t.length := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    rcases a with _ | (_ | _) <;> simp [skip]
    omega

private theorem entry_le (t : Tape) (k : Fin 3) : entry t k ≤ t.length := by
  apply (lead_le _).trans
  have h : ∀ n, (skip^[n] t.tail).length ≤ t.length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (skip_le _).trans ih
  exact h _

variable {X : Type} {C : Ctx X}

private theorem live_test (C : Ctx X) (a : ℕ) :
    Test C (fun x => live (C.track a x)) := by
  refine ⟨a + 1, fun n hn => ?_⟩
  let f : Unit → Fin n := fun _ => ⟨a, hn⟩
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  exact ⟨_, (test_live.reindex hf).mono (fun _ h => h.elim), fun _ => Iff.rfl⟩

private theorem literal_test (C : Ctx X) (a v : ℕ) (b : Bool) (k : Fin 3) :
    Test C (fun x => C.track a x ≠ [] ∧
      entry (C.track a x) k = 2 * (C.track v x).length + b.toNat) := by
  by_cases h : a = v
  · subst v
    refine (Test.const False).congr fun x => iff_false_intro ?_ |>.symm
    rintro ⟨hn, he⟩
    have := List.length_pos_of_ne_nil hn
    have := entry_le (C.track a x) k
    omega
  refine ⟨max a v + 1, fun n hn => ?_⟩
  let f : Option Unit → Fin n
    | none => ⟨a, by omega⟩
    | some _ => ⟨v, by omega⟩
  have hf : Function.Injective f := by
    rintro (_ | _) (_ | _) he <;> simp_all [f, Ne.symm h]
  exact ⟨_, ((test_entry b k).reindex hf).mono (fun _ h => h.elim), fun _ => Iff.rfl⟩

private theorem occurrence_iff {m : ℕ} (i : Fin (m + 1)) (t : Tape) (hm : t.length ≤ m)
    (b : Bool) (k : Fin 3) :
    (live t ∧ t ≠ [] ∧ entry t k = 2 * (m - i.val) + b.toNat) ∨
      (¬live t ∧ i.val = m ∧ decide (k = 0) = b) ↔
    (if live t then (⟨m - entry t k / 2, by omega⟩, decide (entry t k % 2 = 1))
      else (⟨m, by omega⟩, decide (k = 0))) = (i, b) := by
  by_cases ht : live t
  · have hn : t ≠ [] := fun h => by simpa [h] using ht.1
    have he := entry_le t k
    have hi := i.isLt
    cases b <;> simp only [ht, ne_eq, hn, not_false_eq_true, ↓reduceIte, not_true_eq_false,
      true_and, false_and, or_false, Prod.mk.injEq, Fin.ext_iff, Bool.toNat_true,
      Bool.toNat_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  · simp only [ht, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or,
      Prod.mk.injEq, Fin.ext_iff]
    exact and_congr eq_comm Iff.rfl

end Occurrence

open Occurrence

/-- The signed variable at a selected position of a padded clause can be tested
with access to the two suffixes. -/
theorem At.occurs {X : Type} {C : Ctx X} {i j : (x : X) → Pos (C.word x)}
    (hi : At C i) (hj : At C j) (b : Bool) (k : Fin 3) :
    Test C (fun x => padFormula (C.word x) (j x) k = (i x, b)) := by
  have hlast := hi.last
  obtain ⟨a, -, ha⟩ := hj
  obtain ⟨v, -, hv⟩ := hi
  have hl := live_test C a
  have hr := hl.conj (literal_test C a v b k)
  have hd := hl.neg.conj (hlast.conj (Test.const (decide (k = 0) = b)))
  refine (hr.disj hd).congr fun x => ?_
  simp only [padFormula, ha, hv, List.length_map, List.length_drop]
  exact occurrence_iff (i x) (((C.word x).drop (j x).val).map some) (by simp) b k

end NeuralCodes.Cook
