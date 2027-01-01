module

public import TopComb.MarkedPuzzle.Separation

/-!
# Changing the two coordinates in succession

First change only the horizontal positions. With the rightmost
column reserved for the marks, the vertical positions can be
changed without interference between marked and free tiles.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

open unitInterval ContinuousMap

variable (l : Fin m ↪ Fin n)

/-- Intermediate tuple with the initial vertical coordinates. -/
def halfway (p : MarkedBoard l w h) (i : Fin n) : ℝ × ℝ :=
  ((shelf l (projectFree l w h p) i).1,(p.val.val i).2)

theorem horizontal (p : MarkedBoard l w h) (i j : Fin n) (he : i ≠ j) :
    Agrees (p.val.val i) (p.val.val j) (halfway l p i) (halfway l p j) := by
  rcases gap_iff.mp (p.val.property.2 i j he) with hs|hs|hs|hs
  · exact .inl ⟨hs,shelf_horizontal l p i j hs⟩
  · exact .inr (.inl ⟨hs,shelf_horizontal l p j i hs⟩)
  · exact .inr (.inr (.inl ⟨hs,hs⟩))
  exact .inr (.inr (.inr ⟨hs,hs⟩))

theorem vertical (p : MarkedBoard l w h) (i j : Fin n) (he : i ≠ j) :
    Agrees (halfway l p i) (halfway l p j)
      (shelf l (projectFree l w h p) i) (shelf l (projectFree l w h p) j) := by
  rcases gap_iff.mp (p.val.property.2 i j he) with hs|hs|hs|hs
  · have hu := shelf_horizontal l p i j hs
    exact .inl ⟨hu,hu⟩
  · have hu := shelf_horizontal l p j i hs
    exact .inr (.inl ⟨hu,hu⟩)
  · rcases shelf_vertical l p i j hs with hu|hu|hu
    · exact .inl ⟨hu,hu⟩
    · exact .inr (.inl ⟨hu,hu⟩)
    exact .inr (.inr (.inl ⟨hs,hu⟩))
  rcases shelf_vertical l p j i hs with hu|hu|hu
  · exact .inr (.inl ⟨hu,hu⟩)
  · exact .inl ⟨hu,hu⟩
  exact .inr (.inr (.inr ⟨hs,hu⟩))

/-- The configuration after moving only horizontally. -/
def intermediate (hw : n-m+1 ≤ w) (hf : n-m ≤ h) (hm : m ≤ h) :
    C(MarkedBoard l w h,MarkedBoard l w h) where
  toFun p := by
    refine ⟨⟨halfway l p,fun i => ⟨((shelf_fits l hw hf hm _).1 i).1,
      (p.val.property.1 i).2⟩,?_⟩,(shelf_right l _).1,p.property.2⟩
    intro i j hij
    apply gap_iff.mpr
    rcases horizontal l p i j hij with hs|hs|hs|hs
    · exact .inl hs.2
    · exact .inr (.inl hs.2)
    · exact .inr (.inr (.inl hs.2))
    exact .inr (.inr (.inr hs.2))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hc := (shelf_continuous l).comp (projectFree l w h).continuous
    exact continuous_pi fun i => ((continuous_apply i).comp hc).fst.prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).snd

end TopComb.MarkedPuzzle
