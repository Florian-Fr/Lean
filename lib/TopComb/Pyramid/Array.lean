module

public import TopComb.Pyramid.Triangle

/-!
# All inclusions in the interlevel array

The support of each occurrence in a fixed degree is order-convex.
The adjacent inclusions therefore determine the action of every
inclusion on the chosen bases.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {f : X → ℝ} {s : ℕ → ℝ} {i j a b l r n : ℕ}

/-- The entire array with an arrow for every inclusion. -/
structure Grid (k : Type u) [Field k] (β : I → Bar) (f : X → ℝ) {s : ℕ → ℝ}
    (hs : Monotone s) (n : ℕ) where
  /-- Bases on closed bands of arbitrary width. -/
  atLevel : ∀ i j, i ≤ j → j ≤ n → Slice k β f s i j
  maps : ∀ {i j a b} (h : i ≤ j) (ha : a ≤ i) (hb : j ≤ b) (hn : b ≤ n),
    Fits hs (atLevel i j h (hb.trans hn)) (atLevel a b (by omega) hn) ha hb

namespace Rows

variable {hs : Monotone s} (G : Rows k β f hs n (n+1))

/-- Compatibility along the column for a fixed upper endpoint. -/
theorem left (h : i ≤ j) (ha : a ≤ i) (hn : j ≤ n) :
    Fits hs (G.get i j h hn (by omega)) (G.get a j (by omega) hn (by omega)) ha le_rfl := by
  induction ha using Nat.decreasingInduction with
  | self => exact fits_id hs _
  | of_succ a ha ih =>
    cases j with
    | zero => omega
    | succ j =>
      exact ih.comp (G.link a j (by omega) hn (by omega)).2

/-- Compatibility along the row for a fixed lower endpoint. -/
theorem right (h : i ≤ j) (hb : j ≤ b) (hn : b ≤ n) :
    Fits hs (G.get i j h (hb.trans hn) (by omega))
      (G.get i b (by omega) hn (by omega)) le_rfl hb := by
  induction b,hb using Nat.le_induction with
  | base => exact fits_id hs _
  | succ b hb ih =>
    exact (ih (by omega)).comp (G.link i b (by omega) hn (by omega)).1

/-- All maps in the triangle are compatible with the resulting label sets. -/
def grid : Grid k β f hs n where
  atLevel i j h hn := G.get i j h hn (by omega)
  maps h ha hb hn := (G.left h ha (hb.trans hn)).comp (G.right (ha.trans h) hb hn)

end Rows

/-- The full homology array constructed from its two thinnest rows. -/
def pyramid {hs : Monotone s} (G : Rows k β f hs n 1) (ex : ExactTiles k f hs n) :
    Grid k β f hs n := (Rows.fill G ex n).grid

end TopComb.Pyramid
