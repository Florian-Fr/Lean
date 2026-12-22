module

public import NeuralCodes.Digits

/-!
# Existential tests on input positions

An enclosing loop identifies a coordinate by the position of a cursor in the word.
Searching for another coordinate amounts to searching the suffixes of a fresh copy.
-/

@[expose] public section

namespace NeuralCodes.Cook

variable {X Y : Type} {C : Ctx X} {D : Ctx Y} {ρ : Y → X} {i j : X → ℕ}

/-- A natural number represented by the position of a cursor. -/
def Coord (C : Ctx X) (i : X → ℕ) : Prop :=
  ∃ v : (x : X) → Pos (C.word x), At C v ∧ ∀ x, i x = (v x).val

theorem Coord.lift (hi : Coord C i) (e : Ext C D ρ) : Coord D (fun y => i (ρ y)) := by
  obtain ⟨v, ⟨a, ha, hv⟩, he⟩ := hi
  let v' : (y : Y) → Pos (D.word y) := fun y =>
    ⟨(v (ρ y)).val, by rw [e.word]; exact (v (ρ y)).isLt⟩
  refine ⟨v', ⟨a, lt_of_lt_of_le ha e.le, ?_⟩, fun y => he (ρ y)⟩
  intro y
  change D.track a y = ((D.word y).drop (v (ρ y)).val).map some
  rw [e.track a ha y, hv, e.word]

theorem Coord.bound (hi : Coord C i) (x : X) : i x < (C.word x).length + 1 := by
  obtain ⟨v, -, he⟩ := hi
  rw [he]
  exact (v x).isLt

theorem Coord.first (hi : Coord C i) : Test C (fun x => i x = 0) := by
  obtain ⟨v, hv, he⟩ := hi
  exact hv.first.congr (fun x => by rw [he])

theorem Coord.last (hi : Coord C i) : Test C (fun x => i x = (C.word x).length) := by
  obtain ⟨v, hv, he⟩ := hi
  exact hv.last.congr (fun x => by rw [he])

theorem Coord.next (hi : Coord C i) (hj : Coord C j) : Test C (fun x => i x + 1 = j x) := by
  obtain ⟨v, hv, he⟩ := hi
  obtain ⟨u, hu, hf⟩ := hj
  exact (hv.next hu).congr (fun x => by rw [he, hf])

theorem Coord.eq (hi : Coord C i) (hj : Coord C j) : Test C (fun x => i x = j x) := by
  obtain ⟨v, hv, he⟩ := hi
  obtain ⟨u, hu, hf⟩ := hj
  exact (hv.eq hu).congr (fun x => by rw [he, hf])

/-- All the enclosing cursors are preserved when one more position is selected. -/
theorem pushExt (C : Ctx X) : Ext C (push C) Sigma.fst := by
  refine ⟨fun _ => rfl, Nat.le_succ _, ?_⟩
  intro a ha y
  simp [push, ha.ne]

theorem pushAt (C : Ctx X) : At (push C) (fun y => y.2) :=
  ⟨C.used, Nat.lt_succ_self _, fun y => by simp [push]⟩

theorem At.push {i : (x : X) → Pos (C.word x)} (hi : At C i) :
    At (Cook.push C) (fun y => i y.1) := by
  obtain ⟨a, ha, hv⟩ := hi
  exact ⟨a, ha.trans_le (pushExt C).le, fun y => ((pushExt C).track a ha y).trans (hv y.1)⟩

/-- Search all positions of the input, including the empty suffix. -/
theorem Test.position {P : (x : X) → Pos (C.word x) → Prop}
    (h : Test (push C) (fun y => P y.1 y.2)) :
    Test C (fun x => ∃ i, P x i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨max k (C.used + 1), fun n hn => ?_⟩
  obtain ⟨Q, hQ, he⟩ := hk n ((le_max_left _ _).trans hn)
  let i : Fin n := ⟨C.used, (le_max_right _ _).trans hn⟩
  have hi : ¬ (push C).used ≤ i.val := Nat.not_succ_le_self _
  refine ⟨_, (hQ.exSuffix i hi).mono ?_, ?_⟩
  · rintro j (rfl | hj)
    · exact le_rfl
    · exact (Nat.le_succ C.used).trans hj
  intro x
  dsimp only
  rw [C.fresh i.val le_rfl]
  have spec (j : Pos (C.word x)) :
      Q (Function.update (fun a : Fin n => C.track a.val x) i
        ((C.word x).map some |>.drop j.val)) ↔ P x j := by
    refine Iff.trans ?_ (he ⟨x, j⟩)
    apply iff_of_eq
    apply congrArg Q
    funext a
    by_cases ha : a = i
    · subst a
      rw [Function.update_self]
      simp [i, push, List.map_drop]
    rw [Function.update_of_ne ha]
    simp [push, show a.val ≠ C.used from Fin.val_ne_of_ne ha]
  constructor
  · rintro ⟨t, ⟨u, hu⟩, ht⟩
    have hlen := congrArg List.length hu
    simp only [List.length_append, List.length_map] at hlen
    have hj : u.length < (C.word x).length + 1 := by omega
    refine ⟨⟨_, hj⟩, (spec ⟨_, hj⟩).mp ?_⟩
    simpa only [← hu, List.drop_left] using ht
  rintro ⟨a, hp⟩
  exact ⟨_, List.drop_suffix _ _, (spec a).mpr hp⟩

/-- Express the same search using natural number coordinates. -/
theorem Test.existsPos {P : X → ℕ → Prop}
    (h : ∀ {Y : Type} (D : Ctx Y) (ρ : Y → X), Ext C D ρ →
      ∀ i : Y → ℕ, Coord D i → Test D (fun y => P (ρ y) (i y))) :
    Test C (fun x => ∃ i, i < (C.word x).length + 1 ∧ P x i) := by
  have hc : Coord (push C) (fun y => y.2.val) :=
    ⟨fun y => y.2, pushAt C, fun _ => rfl⟩
  have hp := Test.position (P := fun x i => P x i.val) (h _ _ (pushExt C) _ hc)
  exact hp.congr fun _ =>
    ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

/-- A finite disjunction of tests is a test. -/
theorem Test.existsFinite {A : Type} [Finite A] {P : X → A → Prop}
    (h : ∀ a, Test C (fun x => P x a)) : Test C (fun x => ∃ a, P x a) := by
  classical
  let _ := Fintype.ofFinite A
  have aux (s : Finset A) : Test C (fun x => ∃ a ∈ s, P x a) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Test.const (C := C) False)
    | @insert a s _ ih =>
      exact ((h a).disj ih).congr (fun x => by simp)
  simpa using aux Finset.univ

end NeuralCodes.Cook
