module

public import NeuralCodes.Column
public import NeuralCodes.ColumnBounds
public import NeuralCodes.ExistsTest

/-!
# Tests for the column of a vertex

A digit admits equality tests against any position cursor. A column admits equality
tests against the index of any column of the table.
-/

@[expose] public section

namespace NeuralCodes.Cook

variable {X : Type} {C : Ctx X} {i j f g : X → ℕ}

/-- Recognition of a column among the polynomially many column indices. -/
def Seen (C : Ctx X) (a : X → ℕ) : Prop :=
  ∀ z : X → ℕ, Index C width 2 z → Test C (fun x => z x = a x)

/-- A bounded digit whose value can be compared with a cursor position. -/
def Digit (C : Ctx X) (i : X → ℕ) : Prop :=
  (∀ x, i x < (C.word x).length + 1) ∧
    ∀ j : X → ℕ, Coord C j → Test C (fun x => j x = i x)

theorem Coord.digit (hi : Coord C i) : Digit C i :=
  ⟨hi.bound, fun _ hj => hj.eq hi⟩

theorem Digit.zero : Digit C (fun _ => 0) :=
  ⟨fun _ => Nat.succ_pos _, fun _ hj => hj.first⟩

theorem Seen.cond {P : X → Prop} [DecidablePred P] (hp : Test C P)
    (hf : Seen C f) (hg : Seen C g) :
    Seen C (fun x => if P x then f x else g x) := by
  intro z hz
  apply ((hp.conj (hf z hz)).disj (hp.neg.conj (hg z hz))).congr
  intro x
  by_cases h : P x <;> simp [h]

theorem Seen.congr (hf : Seen C f) (he : ∀ x, f x = g x) : Seen C g :=
  (funext he : f = g) ▸ hf

/-- Test the leading label and the two position digits of a column separately. -/
theorem Seen.loc (a : Ink) (hi : Digit C i) (hj : Digit C j) :
    Seen C (fun x => loc ((C.word x).length + 1) a (i x) (j x)) := by
  intro z hz
  rw [Index] at hz
  obtain ⟨q, v, hq, hv, ez⟩ := hz
  rw [Index] at hq
  obtain ⟨p, u, hp, hu, eq⟩ := hq
  rw [Index] at hp
  obtain ⟨b, hb, ep⟩ := hp
  let t := (Fintype.equivFin Ink).symm ⟨b, hb⟩
  have h₁ := hi.2 (fun x => (u x).val) ⟨u, hu, fun _ => rfl⟩
  have h₂ := hj.2 (fun x => (v x).val) ⟨v, hv, fun _ => rfl⟩
  apply ((Test.const (t = a)).conj (h₁.conj h₂)).congr
  intro x
  have e : z x = Cook.loc ((C.word x).length + 1) t (u x).val (v x).val := by
    simp only [ez, eq, ep, Cook.loc, t, Equiv.apply_symm_apply]
  rw [e, loc_eq (u x).isLt (v x).isLt (hi.1 x) (hj.1 x)]

end NeuralCodes.Cook
