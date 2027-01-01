module

public import TopComb.MarkedPuzzle.Allowed
public import Mathlib.Data.Fintype.EquivFin

/-!
# Replacing the occupants of a subboard

The active labels index precisely those tiles occupying a site in
the image of the smaller board. A placement of these labels can
be substituted while fixing every other label.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {α : Type} {n : ℕ} {E : α → α → Prop} {S T : Set α}
    {f g : Fin n ↪ α} {a b c x : α}

open scoped Classical

variable {β : Type} (e : β ↪ α) (f : Fin n ↪ α)

/-- Labels carried by the smaller board. -/
abbrev Active := {i : Fin n // f i ∈ Set.range e}

/-- The number of labels carried by the smaller board. -/
def count := Fintype.card (Active e f)

/-- A local index for every movable tile. -/
def enumerate : Active e f ≃ Fin (count e f) := Fintype.equivFin _

/-- Replace the positions of all active labels by a placement in the smaller board. -/
def update (u : Fin (count e f) ↪ β) (i : Fin n) : α :=
  if hi : f i ∈ Set.range e then e (u (enumerate e f ⟨i,hi⟩)) else f i

theorem update_injective (u : Fin (count e f) ↪ β) : Function.Injective (update e f u) := by
  intro i j h
  by_cases hi : f i ∈ Set.range e
  · by_cases hj : f j ∈ Set.range e
    · rw [update,update,dite_eq_left hi,dite_eq_left hj] at h
      exact congrArg Subtype.val ((enumerate e f).injective (u.injective (e.injective h)))
    rw [update,update,dite_eq_left hi,dite_eq_right hj] at h
    exact False.elim (hj ⟨_,h⟩)
  by_cases hj : f j ∈ Set.range e
  · rw [update,update,dite_eq_right hi,dite_eq_left hj] at h
    exact False.elim (hi ⟨_,h.symm⟩)
  rw [update,update,dite_eq_right hi,dite_eq_right hj] at h
  exact f.injective h

/-- Full placement with the frozen positions adjoined. -/
def frame (u : Fin (count e f) ↪ β) : Fin n ↪ α :=
  ⟨update e f u,update_injective e f u⟩

theorem frame_fixed (h : Fixed (Set.range e) f g)
    (hp : ∀ i, f i ∈ Set.range e → g i ∈ Set.range e) :
    ∃ u, frame e f u = g := by
  have ht (j : Fin (count e f)) : ∃ v, e v = g ((enumerate e f).symm j).val :=
    hp _ ((enumerate e f).symm j).property
  choose u hu using ht
  have hu' : Function.Injective u := by
    intro i j he
    exact (enumerate e f).symm.injective (Subtype.ext (g.injective
      ((hu i).symm.trans ((congrArg e he).trans (hu j)))))
  refine ⟨⟨u,hu'⟩,?_⟩
  ext i
  change update e f _ i = _
  by_cases hi : f i ∈ Set.range e
  · rw [update,dite_eq_left hi]
    exact (hu _).trans (congrArg (fun x : Active e f => g x.val)
      ((enumerate e f).symm_apply_apply ⟨i,hi⟩))
  rw [update,dite_eq_right hi]
  exact (h i hi).symm

end TopComb.MarkedPuzzle
