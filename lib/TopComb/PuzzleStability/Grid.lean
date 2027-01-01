module

public import TopComb.PuzzleStability.Rows

/-!
# Two vacancies suffice for all permutations

If the board is at least as wide as it is high, use the horizontal
rows together with the leftmost column. Transposition deals with
the other aspect ratio.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace TopComb.PuzzleStability

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop}

variable {w h : ℕ}

namespace Grid

variable (G : Grid E w h) {i j : Fin w} {r s : Fin h}

/-- Interchange the two directions of the board. -/
def transpose : Grid E h w where
  site := (prodComm _ _).trans G.site
  row i j r h := G.column r i j h
  column i r s h := G.row r s i h

variable [Fintype α]

include G in
theorem wide (hn : n + 2 ≤ Fintype.card α) (hh : 2 ≤ h) (hw : h ≤ w)
    (x y : α) : Exchange E n x y := by
  obtain ⟨⟨i,r⟩,rfl⟩ := G.site.surjective x
  obtain ⟨⟨j,s⟩,rfl⟩ := G.site.surjective y
  let z : Fin w := ⟨0,by omega⟩
  have he : Exchange E n (G.site (z,r)) (G.site (z,s)) :=
    G.transpose.row_exchange (r := z) hn (by omega) (.inr (.inl rfl)) r s
  exact ((G.row_exchange hn hh (by omega) i z).trans he).trans
    (G.row_exchange hn hh (by omega) z j)

include G in
theorem connected (hn : n + 2 ≤ Fintype.card α) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (f g : Fin n ↪ α) : Slide E f g := by
  rcases le_total h w with h₁ | h₁
  · exact all_placements (G.wide hn hh h₁) f g
  exact all_placements (G.transpose.wide hn hw h₁) f g

end Grid

/-- Integer sites of the grid. -/
abbrev Site (w h : ℕ) := Fin w × Fin h

/-- Horizontal or vertical adjacency. -/
def Adj (x y : Site w h) :=
  (Next x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ Next x.2 y.2)

/-- The rectangular grid with its given coordinates. -/
def board (w h : ℕ) : Grid Adj w h (α := Site w h) where
  site := Equiv.refl _
  row _ _ _ h := .inl ⟨h,rfl⟩
  column _ _ _ h := .inr ⟨rfl,h⟩

theorem puzzle (hn : n + 2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (f g : Fin n ↪ Site w h) : Slide Adj f g :=
  (board w h).connected (by simpa [Site] using hn) hw hh f g

end TopComb.PuzzleStability
