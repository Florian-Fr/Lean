module

public import TopComb.TwoTileBraid.Center
public import Mathlib.Tactic.LinearCombination

/-!
# Deformation to centered configurations

The center of mass moves to the center of the board while the relative
displacement remains constant along the full path.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Complex
open scoped Classical

namespace TopComb.TwoTileBraid

variable {w h : ℕ}

open unitInterval TopComb.PuzzleStability

theorem bound (t : I) {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ blend t x y ∧ blend t x y ≤ 1 := by
  have hu := sub_nonneg.mpr t.property.2
  refine ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg t.property.1 hy.1),?_⟩
  unfold blend
  linarith [mul_le_mul_of_nonneg_left hx.2 hu,mul_le_mul_of_nonneg_left hy.2 t.property.1]

/-- Move the midpoint without altering the relative displacement. -/
def shift (t : I) (x : Board 2 1 1) :=
  PuzzleStability.segment t (center (direction x)).val x.val

theorem bounds (t : I) (x : Board 2 1 1) (i : Fin 2) : Box 1 1 (shift t x i) := by
  have a := (center (direction x)).property.1 i
  have b := x.property.1 i
  simp only [Box,Nat.cast_one] at a b ⊢
  exact ⟨bound t a.1 b.1,bound t a.2 b.2⟩

theorem preserve (t : I) (x : Board 2 1 1) : delta (shift t x) = delta x.val := by
  have e : delta (center (direction x)).val = delta x.val :=
    congrArg Subtype.val (section_eq (direction x))
  have ha := congrArg Complex.re e
  have hb := congrArg Complex.im e
  simp only [delta] at ha hb
  apply Complex.ext <;> simp only [delta,shift,PuzzleStability.segment,blend]
  · linear_combination (1 - (t:ℝ)) * ha
  · linear_combination (1 - (t:ℝ)) * hb

/-- Ordered centering homotopy. -/
def motion : (center.comp direction).Homotopy (ContinuousMap.id _) where
  toFun u := ⟨shift u.1 u.2,bounds u.1 u.2,(fits _ (bounds u.1 u.2)).mpr (by
    rw [preserve]; exact (direction u.2).property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun u : I × Board 2 1 1 => (center (direction u.2)).val) :=
      continuous_subtype_val.comp
        ((center.continuous.comp direction.continuous).comp continuous_snd)
    have hd : Continuous (fun u : I × Board 2 1 1 => u.2.val) :=
      continuous_subtype_val.comp continuous_snd
    apply continuous_pi
    intro i
    have hf := (continuous_apply i).comp hc
    have hg := (continuous_apply i).comp hd
    have ht : Continuous (fun u : I × Board 2 1 1 => u.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hu := continuous_const (y := (1:ℝ)) |>.sub ht
    exact ((hu.mul hf.fst).add (ht.mul hg.fst)).prodMk ((hu.mul hf.snd).add (ht.mul hg.snd))
  map_zero_left x := Subtype.ext (funext fun i => by
    change shift 0 x i = (center (direction x)).val i
    simp [shift,PuzzleStability.segment,blend])
  map_one_left x := Subtype.ext (funext fun i => by
    change shift 1 x i = x.val i
    simp [shift,PuzzleStability.segment,blend])

end TopComb.TwoTileBraid
