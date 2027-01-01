module

public import TopComb.MarkedPuzzle.Change

/-!
# Equivalence with the free point space

For forgotten configurations, undo the ranking and horizontal
translation simultaneously. This gives the second homotopy for the
equivalence with the free configuration space.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

open unitInterval ContinuousMap

variable (l : Fin m ↪ Fin n)

/-- Simultaneously interpolate toward the given points and undo a unit translation. -/
def restore (t : I) (p : Points n) (i : Fin n) : ℝ × ℝ :=
  ((motion t p i).1 - (1-t.val),(motion t p i).2)

theorem restore_injective (t : I) (p : Points n) : Function.Injective (restore t p) := by
  intro i j h
  apply motion_point t p
  unfold restore at h
  exact Prod.ext (sub_left_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem restore_continuous : Continuous (fun x : I × Points n => restore x.1 x.2) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun x : I × Points n => motion x.1 x.2 i) :=
    (continuous_apply i).comp motion_continuous
  have ht : Continuous (fun x : I × Points n => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (hc.fst.sub (continuous_const.sub ht)).prodMk hc.snd

/-- Only the number of free labels is used in the size bound for the left board. -/
def shelfEquiv (hw : n-m+1 ≤ w) (hf : n-m ≤ h) (hm : m ≤ h) :
    MarkedBoard l w h ≃ₕ Points (n-m) where
  toFun := projectFree l w h
  invFun := fillShelf l hw hf hm
  left_inv := ⟨(arrangeHomotopy l hw hf hm).symm⟩
  right_inv := ⟨{
    toFun := fun x => ⟨_,restore_injective x.1 x.2⟩
    continuous_toFun := restore_continuous.subtype_mk _
    map_zero_left := fun p => by
      refine Subtype.ext (funext fun i => ?_)
      change restore 0 p i = shelf l p (remainder l i).val
      simp [restore,shelf_free]
    map_one_left := fun p => by
      refine Subtype.ext (funext fun i => ?_)
      change restore 1 p i = p.val i
      simp [restore,motion_one] }⟩

end TopComb.MarkedPuzzle
