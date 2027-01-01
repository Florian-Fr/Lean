module

public import TopComb.MarkedPuzzle.Intermediate

/-!
# Homotopy through marked boards

The continuous family of two-stage paths connects every marked
board to the placement determined by its free points.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

open unitInterval ContinuousMap

variable (l : Fin m ↪ Fin n)

/-- Linear interpolation of families with compatible signed separations. -/
def line {X : Type} [TopologicalSpace X] (f g : C(X,MarkedBoard l w h))
    (ha : ∀ x i j, i ≠ j → Agrees ((f x).val.val i) ((f x).val.val j)
      ((g x).val.val i) ((g x).val.val j)) : Homotopy f g where
  toFun x := ⟨⟨_,segment_fits x.1 (f x.2).val (g x.2).val (ha x.2)⟩,
    segment_right x.1 (f x.2).property (g x.2).property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have he (k : C(X,MarkedBoard l w h)) :
        Continuous (fun x : I × X => (k x.2).val.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp (k.continuous.comp continuous_snd)))
    have ht : Continuous (fun x : I × X => x.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hs := (continuous_const (y := (1:ℝ))).sub ht
    exact ((hs.mul (he f).fst).add (ht.mul (he g).fst)).prodMk
      ((hs.mul (he f).snd).add (ht.mul (he g).snd))
  map_zero_left x := Subtype.ext (Subtype.ext (by funext i; simp [segment,blend]))
  map_one_left x := Subtype.ext (Subtype.ext (by funext i; simp [segment,blend]))

/-- The identity deforms to the placement on the left board and right column. -/
def arrangeHomotopy (hw : n-m+1 ≤ w) (hf : n-m ≤ h) (hm : m ≤ h) :
    Homotopy (ContinuousMap.id (MarkedBoard l w h))
      ((fillShelf l hw hf hm).comp (projectFree l w h)) :=
  (line l _ (intermediate l hw hf hm) (horizontal l)).trans (line l _ _ (vertical l))

end TopComb.MarkedPuzzle
