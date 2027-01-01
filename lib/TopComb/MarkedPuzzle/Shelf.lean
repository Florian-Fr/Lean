module

public import TopComb.MarkedPuzzle.Realize

/-!
# Placing free points to the left of the marked column

Place the marked tiles at consecutive rightmost sites and translate
the continuous ranks of the free labels one unit to the left.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

open unitInterval ContinuousMap

variable (l : Fin m ↪ Fin n)

open scoped Classical

/-- Position of the marks in the right column and the free points in the left board. -/
def shelf (p : Points (n-m)) (x : Fin n) : ℝ × ℝ :=
  if hx : x ∈ Set.range l then (-(1/2),center (Classical.choose hx))
  else
    let z := motion 0 p ((remainder l).symm ⟨x,hx⟩)
    (z.1-1,z.2)

theorem shelf_mark (p : Points (n-m)) (i : Fin m) :
    shelf l p (l i) = (-(1/2),center i) := by
  have hi : l i ∈ Set.range l := ⟨i,rfl⟩
  rw [shelf,dite_eq_left hi,l.injective (Classical.choose_spec hi)]

theorem shelf_free (p : Points (n-m)) (i : Fin (n-m)) :
    shelf l p (remainder l i).val = ((motion 0 p i).1-1,(motion 0 p i).2) := by
  rw [shelf,dite_eq_right (remainder l i).property]
  simp

theorem shelf_continuous : Continuous (shelf l) := by
  apply continuous_pi
  intro i
  rcases labels l i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp only [shelf_mark]
    exact continuous_const
  simp only [shelf_free]
  have ht : Continuous (fun p : Points (n-m) => motion 0 p j) :=
    (continuous_apply j).comp (motion_continuous.comp (continuous_const.prodMk continuous_id))
  exact (ht.fst.sub continuous_const).prodMk ht.snd

theorem shelf_left (p : Points (n-m)) (i : Fin m) (j : Fin (n-m)) :
    1 ≤ (shelf l p (l i)).1 - (shelf l p (remainder l j).val).1 := by
  rw [shelf_mark,shelf_free]
  have hj : (motion 0 p j).1 ≤ -(1/2) := ((motion_zero le_rfl le_rfl p).1 j).1.2
  dsimp only
  linarith

theorem shelf_right (p : Points (n-m)) : Rightmost l (shelf l p) := by
  constructor
  · intro i j
    rcases labels l j with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [shelf_mark,shelf_mark]
    exact sub_nonneg.mp (zero_le_one.trans (shelf_left l p i k))
  intro i j hij
  rw [shelf_mark,shelf_mark]
  exact sub_pos.mp (zero_lt_one.trans_le (center_step.mpr hij))

end TopComb.MarkedPuzzle
