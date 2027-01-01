module

public import TopComb.PuzzleStability.Lattice
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Rounding to the integer grid

The floor of the distance from the nearest admissible center at
the north-east corner rounds toward this corner. Unit separations
are preserved with the same sign throughout the straight segment.
-/

@[expose] public section

noncomputable section

open Finset unitInterval

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

/-- Index of the rounded coordinate. -/
def snap {x : ℝ} (hx : Inside w x) : Fin w :=
  ⟨⌊-x - 1/2⌋₊,(Nat.floor_lt (by linarith [hx.2])).mpr (by linarith [hx.1])⟩

theorem snap_step {x y : ℝ} (hx : Inside w x) (hy : Inside w y) (h : 1 ≤ x - y) :
    1 ≤ center (snap hx) - center (snap hy) := by
  rw [center_step]
  change ⌊-x - 1/2⌋₊ + 1 ≤ ⌊-y - 1/2⌋₊
  apply Nat.le_floor
  rw [Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ -x - 1/2 by linarith [hx.2])]

/-- Rounded site for a single tile. -/
def rounded (p : Squares n w h) (i : Fin n) : Site w h :=
  (snap (p.property.1 i).1,snap (p.property.1 i).2)

theorem aligned (p : Squares n w h) (i j : Fin n) (hne : i ≠ j) :
    Agrees (p.val i) (p.val j) (location (rounded p i)) (location (rounded p j)) := by
  rcases gap_iff.mp (p.property.2 i j hne) with h|h|h|h
  · exact .inl ⟨h,snap_step (p.property.1 i).1 (p.property.1 j).1 h⟩
  · exact .inr (.inl ⟨h,snap_step (p.property.1 j).1 (p.property.1 i).1 h⟩)
  · exact .inr (.inr (.inl ⟨h,snap_step (p.property.1 i).2 (p.property.1 j).2 h⟩))
  exact .inr (.inr (.inr ⟨h,snap_step (p.property.1 j).2 (p.property.1 i).2 h⟩))

theorem rounded_injective (p : Squares n w h) : Function.Injective (rounded p) := by
  intro i j he
  by_contra hne
  have ha := aligned p i j hne
  simp [he,Agrees,not_le.mpr (zero_lt_one : (0:ℝ) < 1)] at ha

/-- The discrete puzzle reached by rounding the center of each tile. -/
def tiles (p : Squares n w h) : Fin n ↪ Site w h := ⟨rounded p,rounded_injective p⟩

theorem rounding (p : Squares n w h) : Joined p (place (tiles p)) :=
  straight p _ (aligned p)

/-- Proposition 2.9, path connectedness with two vacancies. -/
theorem connected (hn : n + 2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    PathConnectedSpace (Squares n w h) where
  nonempty := by
    have hc : Fintype.card (Fin n) ≤ Fintype.card (Site w h) := by simp [Site]; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨place f⟩
  joined p q := ((rounding p).trans
    (realize (puzzle hn hw hh (tiles p) (tiles q)))).trans (rounding q).symm

end TopComb.PuzzleStability
