module

public import TopComb.MarkedPuzzle.Arrange

/-!
# Separations under rearrangement

A signed horizontal unit gap survives. A signed vertical unit
gap survives unless a mark is separated horizontally from a free tile.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

open unitInterval ContinuousMap

variable (l : Fin m ↪ Fin n)

variable (p : MarkedBoard l w h)

theorem shelf_horizontal (x y : Fin n) (he : 1 ≤ (p.val.val x).1 - (p.val.val y).1) :
    1 ≤ (shelf l (projectFree l w h p) x).1 - (shelf l (projectFree l w h p) y).1 := by
  rcases labels l y with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · linarith [p.property.1 j x]
  rcases labels l x with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact shelf_left l _ i j
  rw [shelf_free,shelf_free]
  simp only [sub_sub_sub_cancel_right]
  let q := projectFree l w h p
  exact mix_step 0 (fun k => (q.val k).1) i j (radius_pos q) (radius_le q) le_rfl he

theorem shelf_vertical (x y : Fin n) (he : 1 ≤ (p.val.val x).2 - (p.val.val y).2) :
    let q := shelf l (projectFree l w h p)
    1 ≤ (q x).1 - (q y).1 ∨ 1 ≤ (q y).1 - (q x).1 ∨ 1 ≤ (q x).2 - (q y).2 := by
  dsimp only
  rcases labels l x with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases labels l y with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [shelf_mark,shelf_mark]
    refine .inr (.inr (center_step.mpr ?_))
    rcases lt_trichotomy i j with hij|hij|hij
    · exact hij
    · subst j; linarith
    linarith [p.property.2 j i hij]
  · exact .inl (shelf_left l _ i j)
  · exact .inr (.inl (shelf_left l _ j i))
  rw [shelf_free,shelf_free]
  let q := projectFree l w h p
  exact .inr (.inr (mix_step 0 (fun k => (q.val k).2) i j
    (radius_pos q) (radius_le q) le_rfl he))

end TopComb.MarkedPuzzle
