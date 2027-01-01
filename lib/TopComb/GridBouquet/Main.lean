module

public import TopComb.GridBouquet.Collapse
public import TopComb.GridBouquet.Edges
public import TopComb.Vacancy.Continuous

/-!
# The wedge of circles in the one-vacancy theorem

Alvarado-Garduño, González and Kahle, Theorem 1.2, second assertion.
The circle indices are precisely the elementary rectangles of the board.
-/

@[expose] public section

noncomputable section

open Topology unitInterval TauCeti
open scoped Classical

namespace TopComb.GridBouquet

open ContinuousMap TopComb.GridWire TopComb.SquareSnap

theorem attachment (p q : ℕ) : Attachment (comb p q) bar :=
  ⟨bar_comb,bar_sep,bar_onto⟩

/-- The homotopy type of the grid, including grids with only one row or column. -/
def grid (p q : ℕ) : ↥(Wire p q) ≃ₕ Bouquet (Fin p × Fin q) := by
  letI : CompactSpace ↥(Wire p q) := (homeo p q).compactSpace
  letI : CompactSpace ↥(comb p q) := isCompact_iff_compactSpace.mp (closed p q).isCompact
  letI := tree p q
  exact collapse (attachment p q)

/-- The continuous unordered square configuration space with one free position
is homotopy equivalent to a wedge of circles. -/
def theorem12 (w h : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    UC (w*h-1) (w-1) (h-1) ≃ₕ Bouquet (Fin (w-1) × Fin (h-1)) := by
  refine (Vacancy.equivalence ?_).trans (grid _ _)
  have : 1 ≤ w*h := Nat.mul_pos (by omega) (by omega)
  rw [Nat.sub_add_cancel this,Nat.sub_add_cancel (show 1 ≤ w by omega),
    Nat.sub_add_cancel (show 1 ≤ h by omega)]

end TopComb.GridBouquet
