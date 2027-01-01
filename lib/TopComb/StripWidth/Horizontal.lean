module

public import TopComb.StripWidth.Motion
public import TopComb.PuzzleStability.Axis
public import Mathlib.Analysis.Convex.Basic

/-!
# Horizontal compression of unit squares

The continuous rank is taken in the horizontal direction only. Equal or
nearly equal horizontal coordinates require no separation in that direction.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap TopComb.PuzzleStability unitInterval Set ContinuousMap

namespace TopComb.StripWidth

variable {n w h : ℕ} {S : Set ℝ}

/-- Unit squares have disjoint interiors. -/
def Apart (u v : Pt) :=
  u.1+1 ≤ v.1 ∨ v.1+1 ≤ u.1 ∨ u.2+1 ≤ v.2 ∨ v.2+1 ≤ u.2

/-- Unit squares whose centers lie in a product of intervals. -/
def InStrip (S : Set ℝ) (h : ℕ) (p : Layout n) :=
  (∀ i, (p i).1 ∈ S ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ h) ∧
    ∀ i j, i ≠ j → Apart (p i) (p j)

/-- Horizontal coordinate after packing. -/
def rank (p : Layout n) (i : Fin n) := -(1/2) - axis 1 (fun j => -(p j).1) i

theorem rank_mem (hw : n ≤ w+1) (p : Layout n) (i : Fin n) :
    rank p i ∈ Icc 0 (w : ℝ) := by
  obtain ⟨a,b⟩ := axis_inside hw 1 (fun j => -(p j).1) i
  rw [Nat.cast_succ] at a
  unfold rank
  exact ⟨by linarith,by linarith⟩

theorem rank_step (p : Layout n) (i j : Fin n) (h : (p i).1 + 1 ≤ (p j).1) :
    rank p i + 1 ≤ rank p j := by
  have he := axis_step (fun j => -(p j).1) i j (show (0:ℝ) < 1 by norm_num) (by linarith)
  unfold rank
  linarith

theorem rank_perm (p q : Layout n) (e : Equiv.Perm (Fin n)) (he : ∀ i, p i = q (e i))
    (i : Fin n) : rank p i = rank q (e i) := by
  unfold rank axis
  congr 2
  exact Fintype.sum_equiv e _ _ fun j => by simp only [he]

/-- Interpolate between the rank and the original horizontal coordinate. -/
def slide (t : I) (p : Layout n) : Layout n :=
  fun i => (blend t (rank p i) (p i).1,(p i).2)

theorem slide_step (t : I) (p : Layout n) (i j : Fin n) (h : (p i).1 + 1 ≤ (p j).1) :
    (slide t p i).1 + 1 ≤ (slide t p j).1 := by
  have he := blend_step t (u := rank p j) (v := rank p i) (x := (p j).1) (y := (p i).1)
    ⟨by linarith [rank_step p i j h],by linarith⟩
  unfold slide
  linarith

theorem slide_apart (t : I) (p : Layout n) (i j : Fin n) (ha : Apart (p i) (p j)) :
    Apart (slide t p i) (slide t p j) :=
  ha.imp (slide_step t p i j) (Or.imp (slide_step t p j i) id)

theorem slide_preserves (hw : n ≤ w+1) (hS : Convex ℝ S) (hs : Icc 0 (w:ℝ) ⊆ S)
    (t : I) (p : Layout n) (hp : InStrip S h p) : InStrip S h (slide t p) := by
  refine ⟨fun i => ⟨?_,(hp.1 i).2⟩,fun i j hij => slide_apart t p i j (hp.2 i j hij)⟩
  exact hS (hs (rank_mem hw p i)) (hp.1 i).1 (sub_nonneg.mpr t.property.2) t.property.1
    (sub_add_cancel _ _)

theorem slide_continuous :
    Continuous (fun x : I × Layout n => slide x.1 x.2) := by
  unfold slide blend rank axis weight
  fun_prop

/-- Enlargement on one axis from a board wide enough for a single row. -/
def widen (h : ℕ) (hw : n ≤ w+1) (hS : Convex ℝ S) (hs : Icc 0 (w:ℝ) ⊆ S) :
    Motion (n := n) (InStrip (Icc 0 (w:ℝ)) h) (InStrip S h) where
  sub p hp := ⟨fun i => ⟨hs (hp.1 i).1,(hp.1 i).2⟩,hp.2⟩
  move := slide
  cont := slide_continuous
  perm t p q e he i := by
    unfold slide
    rw [rank_perm p q e he,he]
  start p hp := by
    refine ⟨fun i => ⟨?_,(hp.1 i).2⟩,fun i j hij => slide_apart _ p i j (hp.2 i j hij)⟩
    simpa [slide,blend] using rank_mem hw p i
  finish p := by funext i; simp [slide,blend]
  small := slide_preserves hw (convex_Icc _ _) (Set.Subset.refl _)
  large := slide_preserves hw hS hs

end TopComb.StripWidth
