module

public import TopComb.MarkedPuzzle.Frame

/-!
# Lifting slides from the smaller board

Lift each elementary move along an embedding preserving adjacency.
Outside the image, all tiles remain fixed.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop} {S T : Set α}
    {f g : Fin n ↪ α} {a b c x : α}

open scoped Classical

variable {β : Type} (e : β ↪ α) (f : Fin n ↪ α)

omit [DecidableEq α] in
theorem frame_free (u : Fin (count e f) ↪ β) (b : β) :
    Free (frame e f u) (e b) ↔ Free u b := by
  constructor
  · intro h i hi
    apply h ((enumerate e f).symm i).val
    change update e f u _ = _
    rw [update,dite_eq_left ((enumerate e f).symm i).property]
    simp only [Subtype.coe_eta,Equiv.apply_symm_apply,hi]
  intro h i hi
  change update e f u i = _ at hi
  by_cases hc : f i ∈ Set.range e
  · rw [update,dite_eq_left hc] at hi
    exact h _ (e.injective hi)
  rw [update,dite_eq_right hc] at hi
  exact hc ⟨_,hi.symm⟩

variable [DecidableEq β]

theorem frame_flip (u : Fin (count e f) ↪ β) (x y : β) :
    frame e f (flipAt x y u) = flipAt (e x) (e y) (frame e f u) := by
  ext i
  change update e f _ i = swap (e x) (e y) (update e f u i)
  by_cases hi : f i ∈ Set.range e
  · rw [update,update,dite_eq_left hi,dite_eq_left hi,flip_eq,e.swap_apply]
  rw [update,update,dite_eq_right hi,dite_eq_right hi,swap_apply_of_ne_of_ne]
  · exact fun h => hi ⟨_,h.symm⟩
  exact fun h => hi ⟨_,h.symm⟩

theorem frame_slide {G : β → β → Prop} (he : ∀ x y, G x y → E (e x) (e y))
    {u v : Fin (count e f) ↪ β} (h : Slide G u v) :
    Slide (Within E (Set.range e)) (frame e f u) (frame e f v) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih hk => exact ih.trans hk
  | symm _ ih => exact ih.symm
  | @step u x y hx hu =>
    rw [frame_flip]
    exact .step ⟨he x y hx,⟨_,rfl⟩,⟨_,rfl⟩⟩
      (hu.imp (frame_free e f _ _).mpr (frame_free e f _ _).mpr)

end TopComb.MarkedPuzzle
