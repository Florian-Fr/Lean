module

public import TopComb.PuzzleStability.Board

/-!
# Cubical and continuous configurations of squares

Translate each coordinate of the centers to the interval from zero
to the side length minus one. The parameters w and h count unit
intervals in this translated center rectangle.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.SquareSnap

variable {n w h : ℕ}

/-- The center of a square. -/
abbrev Pt := ℝ × ℝ

/-- The translated center rectangle. -/
def Box (w h : ℕ) (x : Pt) :=
  (0 ≤ x.1 ∧ x.1 ≤ w) ∧ (0 ≤ x.2 ∧ x.2 ≤ h)

/-- A whole grid interval between two coordinates. -/
def GridSep (x y : ℝ) := ∃ k : ℕ, x ≤ k ∧ (k : ℝ)+1 ≤ y

/-- The discrete cubical configuration space. -/
abbrev Discrete (n w h : ℕ) :=
  {p : Fin n → Pt // (∀ i, Box w h (p i)) ∧ ∀ i j, i ≠ j →
    GridSep (p i).1 (p j).1 ∨ GridSep (p j).1 (p i).1 ∨
    GridSep (p i).2 (p j).2 ∨ GridSep (p j).2 (p i).2}

/-- The continuous square configuration space. -/
abbrev Board (n w h : ℕ) :=
  {p : Fin n → Pt // (∀ i, Box w h (p i)) ∧ ∀ i j, i ≠ j →
    (p i).1+1 ≤ (p j).1 ∨ (p j).1+1 ≤ (p i).1 ∨
    (p i).2+1 ≤ (p j).2 ∨ (p j).2+1 ≤ (p i).2}

theorem GridSep.le {x y : ℝ} (h : GridSep x y) : x + 1 ≤ y := by
  obtain ⟨k,hk,hl⟩ := h
  exact (add_le_add_left hk _).trans hl

/-- The tautological inclusion of the cubical space. -/
def inclusion (n w h : ℕ) : C(Discrete n w h, Board n w h) where
  toFun p := ⟨p.val,p.property.1,fun i j hij =>
    (p.property.2 i j hij).imp GridSep.le (Or.imp GridSep.le (Or.imp GridSep.le GridSep.le))⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

end TopComb.SquareSnap
