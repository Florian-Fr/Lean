module

public import TopComb.SquareSnap.Board

/-!
# Forgetting the labels of the squares

Take the topological quotient by permutations of the labels,
with the subspace topology before passing to the quotient.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.SquareSnap

variable {n w h : ℕ}

/-- Placements differing by a permutation of the labels. -/
def orbit (P : (Fin n → Pt) → Prop) : Setoid {p // P p} where
  r x y := ∃ e : Equiv.Perm (Fin n), ∀ i, x.val i = y.val (e i)
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _,fun _ => rfl⟩
    symm := by
      rintro _ _ ⟨e,h⟩
      exact ⟨e.symm,fun i => by rw [h,e.apply_symm_apply]⟩
    trans := by
      rintro _ _ _ ⟨e,h⟩ ⟨d,g⟩
      exact ⟨e.trans d,fun i => (h i).trans (g _)⟩ }

/-- Unordered cubical square configurations. -/
abbrev UX (n w h : ℕ) := Quotient (orbit (n := n) (fun p =>
  (∀ i, Box w h (p i)) ∧ ∀ i j, i ≠ j →
    GridSep (p i).1 (p j).1 ∨ GridSep (p j).1 (p i).1 ∨
    GridSep (p i).2 (p j).2 ∨ GridSep (p j).2 (p i).2))

/-- Unordered continuous square configurations. -/
abbrev UC (n w h : ℕ) := Quotient (orbit (n := n) (fun p =>
  (∀ i, Box w h (p i)) ∧ ∀ i j, i ≠ j →
    (p i).1+1 ≤ (p j).1 ∨ (p j).1+1 ≤ (p i).1 ∨
    (p i).2+1 ≤ (p j).2 ∨ (p j).2+1 ≤ (p i).2))

end TopComb.SquareSnap
