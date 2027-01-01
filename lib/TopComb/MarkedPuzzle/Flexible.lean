module

public import TopComb.MarkedPuzzle.Region
public import TopComb.MarkedPuzzle.Base

/-!
# The free part of a board with an initial marked column

Start with the rectangle after deleting the rightmost column.
Attach the vacant part of that column, one site at a time,
from bottom to top.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

/-- The rectangle to the left of the reserved column. -/
def interior (w h : ℕ) : Site w h ↪ Site (w+1) h where
  toFun z := (z.1.succ,z.2)
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    simp at he
    exact Prod.ext he.1 he.2

theorem image_interior : Set.range (interior w h) = region (w+1) h h := by
  ext ⟨i,j⟩
  constructor
  · rintro ⟨⟨k,l⟩,he⟩
    rw [← he]
    exact .inl (Nat.succ_pos k.val)
  rintro (hi|hi)
  · change 1 ≤ i.val at hi
    refine ⟨(⟨i.val-1,by omega⟩,j),Prod.ext (Fin.ext ?_) rfl⟩
    change i.val-1+1 = i.val
    omega
  exact absurd hi j.isLt.not_ge

theorem interior_adj (x y : Site w h) (he : Adj x y) : Adj (interior w h x) (interior w h y) := by
  rcases he with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨by simpa [Next,interior] using u,v⟩
  exact .inr ⟨congrArg Fin.succ u,v⟩

theorem flexible_base (hw : 3 ≤ w) (hh : 2 ≤ h) (hn : n+2 ≤ w*h) :
    Flexible Adj n (region w h h) := by
  cases w with
  | zero => omega
  | succ w =>
    rw [← image_interior]
    refine inherit_flexible _ interior_adj (by simpa [Site] using hn)
      (fun k hk => puzzle ?_ (by omega) hh)
    simpa [Site] using hk

theorem flexible (hw : 3 ≤ w) (hh : 2 ≤ h) (hn : n+2 ≤ w*h) (hm : m ≤ h) :
    Flexible Adj n (region w h m) := by
  have iter (k : ℕ) : ∀ j, j+k=h → Flexible Adj n (region w h j) := by
    induction k with
    | zero =>
      intro j he
      rw [Nat.add_zero] at he
      rw [he]
      exact flexible_base hw hh hn
    | succ k ih =>
      intro j he
      exact grow hw hh hn ⟨j,by omega⟩ (ih (j+1) (by omega))
  exact iter (h-m) m (by omega)

end TopComb.MarkedPuzzle
