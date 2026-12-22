module

public import NeuralCodes.Cursor

/-!
# Logical and output operations at a cursor context

Two programs can use a common number of cursors by taking the larger of their two
thresholds. A finite family of tests for the value of a parameter permits selecting
an output program according to the value at the current input.
-/

@[expose] public section

namespace NeuralCodes.Cook

open NeuralCodes.Stack

variable {X A : Type} {C : Ctx X} {P Q : X → Prop} {f g : X → Tape}

theorem Test.congr (h : Test C P) (he : ∀ x, P x ↔ Q x) : Test C Q :=
  (funext fun x => propext (he x) : P = Q) ▸ h

theorem Test.const (p : Prop) : Test C (fun _ => p) := by
  classical
  refine ⟨0, fun n _ => ⟨fun _ => p, ?_, fun _ => Iff.rfl⟩⟩
  refine ⟨Unit, inferInstance, ⟨(), fun _ _ => (.inr (decide p), fun _ => .stay)⟩,
    1, fun _ _ _ _ _ => ⟨1, decide p, by simp, decide_eq_true_iff, .last rfl⟩⟩

theorem Test.neg (h : Test C P) : Test C (fun x => ¬ P x) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun n hn => ?_⟩
  obtain ⟨_, ht, he⟩ := hk n hn
  exact ⟨_, ht.neg, fun x => not_congr (he x)⟩

theorem Test.conj (hp : Test C P) (hq : Test C Q) : Test C (fun x => P x ∧ Q x) := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hq
  refine ⟨max k l, fun n hn => ?_⟩
  obtain ⟨_, ht, he⟩ := hk n (le_trans (le_max_left ..) hn)
  obtain ⟨_, hu, hd⟩ := hl n (le_trans (le_max_right ..) hn)
  exact ⟨_, ht.conj hu, fun x => and_congr (he x) (hd x)⟩

theorem Test.disj (hp : Test C P) (hq : Test C Q) : Test C (fun x => P x ∨ Q x) := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hq
  refine ⟨max k l, fun n hn => ?_⟩
  obtain ⟨_, ht, he⟩ := hk n (le_trans (le_max_left ..) hn)
  obtain ⟨_, hu, hd⟩ := hl n (le_trans (le_max_right ..) hn)
  exact ⟨_, ht.disj hu, fun x => or_congr (he x) (hd x)⟩

theorem Write.congr (h : Write C f) (he : ∀ x, f x = g x) : Write C g :=
  (funext he : f = g) ▸ h

theorem Write.const (t : Tape) : Write C (fun _ => t) :=
  ⟨0, fun _ _ => ⟨_, Prints.const t, fun _ => rfl⟩⟩

theorem Write.append (hf : Write C f) (hg : Write C g) :
    Write C (fun x => f x ++ g x) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨max k l, fun n hn => ?_⟩
  obtain ⟨_, ht, he⟩ := hk n (le_trans (le_max_left ..) hn)
  obtain ⟨_, hu, hd⟩ := hl n (le_trans (le_max_right ..) hn)
  exact ⟨_, ht.append hu, fun x => congrArg₂ (· ++ ·) (he x) (hd x)⟩

theorem Write.branch [DecidablePred P] (hp : Test C P) (hf : Write C f) (hg : Write C g) :
    Write C (fun x => if P x then f x else g x) := by
  classical
  obtain ⟨j, hj⟩ := hp
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨max j (max k l), fun n hn => ?_⟩
  obtain ⟨_, ht, he⟩ := hj n (by omega)
  obtain ⟨_, hu, hd⟩ := hk n (by omega)
  obtain ⟨_, hv, hc⟩ := hl n (by omega)
  exact ⟨_, Prints.branch ht hu hv, fun x => by simp only [he x, hd x, hc x]⟩

theorem Write.flatMap {B : Type} {f : X → B → Tape} (l : List B)
    (h : ∀ b, Write C (fun x => f x b)) : Write C (fun x => l.flatMap (f x)) := by
  induction l with
  | nil => exact const []
  | cons b l ih => exact (h b).append ih

/-- A finite-valued parameter is available through tests for each possible value. -/
def Known (C : Ctx X) {A : Type} (a : X → A) := ∀ v, Test C (fun x => a x = v)

theorem Test.known [DecidablePred P] (h : Test C P) :
    Known C (fun x => decide (P x)) := by
  intro b
  cases b
  · exact h.neg.congr (fun _ => by simp)
  · exact h.congr (fun _ => by simp)

/-- Select the output by a finite sequence of tests. -/
theorem Known.choose [Finite A] {a : X → A} (ha : Known C a) {f : X → A → Tape}
    (h : ∀ v, Write C (fun x => f x v)) : Write C (fun x => f x (a x)) := by
  classical
  let _ := Fintype.ofFinite A
  have aux (s : Finset A) :
      Write C (fun x => if a x ∈ s then f x (a x) else []) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Write.const (C := C) [])
    | @insert b s _ ih =>
      apply (Write.branch (ha b) (h b) ih).congr
      intro x
      by_cases hb : a x = b <;> simp [hb]
  simpa using aux Finset.univ

end NeuralCodes.Cook
