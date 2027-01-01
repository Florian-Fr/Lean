module

public import TopComb.MarkedPuzzle.Shelf

/-!
# The marked board map

The free tiles require at most one row and one column per tile.
The marked tiles have a column of their own.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

open unitInterval ContinuousMap

variable (l : Fin m ↪ Fin n)

theorem shelf_gap (p : Points (n-m)) (x y : Fin n) (hne : x ≠ y) :
    1 ≤ gap (shelf l p x) (shelf l p y) := by
  rcases labels l x with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases labels l y with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [shelf_mark,shelf_mark,gap_iff]
    rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (congrArg l he)) with he|he
    · exact .inr (.inr (.inl (center_step.mpr he)))
    exact .inr (.inr (.inr (center_step.mpr he)))
  · exact gap_iff.mpr (.inl (shelf_left l p i j))
  · exact gap_iff.mpr (.inr (.inl (shelf_left l p j i)))
  have hu : i ≠ j := by rintro rfl; contradiction
  rw [shelf_free,shelf_free]
  simpa only [gap,sub_sub_sub_cancel_right] using (motion_zero le_rfl le_rfl p).2 i j hu

variable (hw : n-m+1 ≤ w) (hf : n-m ≤ h) (hm : m ≤ h)

include hw hf hm in
theorem shelf_fits (p : Points (n-m)) : Fits w h (shelf l p) := by
  refine ⟨fun x => ?_,shelf_gap l p⟩
  have hu : ((n-m:ℕ):ℝ)+1 ≤ w := by exact_mod_cast hw
  rcases labels l x with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [shelf_mark]
    have hb : (m:ℝ) ≤ h := by exact_mod_cast hm
    obtain ⟨ha,hc⟩ := center_inside i
    exact ⟨⟨by dsimp only; linarith [Nat.cast_nonneg (α := ℝ) (n-m)],le_rfl⟩,
      by dsimp only; linarith,hc⟩
  rw [shelf_free]
  obtain ⟨⟨ha,hb⟩,hc⟩ := (motion_zero le_rfl hf p).1 i
  exact ⟨⟨by dsimp only; linarith,by dsimp only; linarith⟩,hc⟩

/-- Place marked labels to the right of the ranked free points. -/
def fillShelf (hw : n-m+1 ≤ w) (hf : n-m ≤ h) (hm : m ≤ h) :
    C(Points (n-m),MarkedBoard l w h) where
  toFun p := ⟨⟨_,shelf_fits l hw hf hm p⟩,shelf_right l p⟩
  continuous_toFun := ((shelf_continuous l).subtype_mk _).subtype_mk _

/-- Keep the coordinates of the unmarked points. -/
def projectFree (w h : ℕ) : C(MarkedBoard l w h,Points (n-m)) :=
  (forget l).comp (marked l w h)

end TopComb.MarkedPuzzle
