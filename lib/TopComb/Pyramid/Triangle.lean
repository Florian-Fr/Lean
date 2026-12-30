module

public import TopComb.Pyramid.Tile

/-!
# Triangular iteration of the diamond rule

Extend the first two rows of the array of closed bands one width at a
time. All old bases remain fixed. A tile uses only the preceding two
rows, so all the new bases of a row can be chosen simultaneously.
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

/-- Chosen bases and compatible arrows on every band of width at most m. -/
structure Rows (k : Type u) [Field k] (β : I → Bar) (f : X → ℝ) {s : ℕ → ℝ}
    (hs : Monotone s) (n m : ℕ) where
  /-- Bases on closed bands. -/
  get : ∀ i j, i ≤ j → j ≤ n → j ≤ i+m → Slice k β f s i j
  link : ∀ i j (h : i ≤ j) (hn : j+1 ≤ n) (hw : j+1 ≤ i+m),
    Fits hs (get i j h (by omega) (by omega)) (get i (j+1) (by omega) hn hw)
      le_rfl (Nat.le_succ j) ∧
    Fits hs (get (i+1) (j+1) (by omega) hn (by omega)) (get i (j+1) (by omega) hn hw)
      (Nat.le_succ i) le_rfl

/-- Exact Mayer–Vietoris diamonds throughout the finite array. -/
def ExactTiles (k : Type u) [Field k] (f : X → ℝ) {s : ℕ → ℝ} (hs : Monotone s) (n : ℕ) :=
  ∀ i j, i < j → j+1 ≤ n →
    Diamond k f (hs (Nat.le_succ i)) (hs (Nat.le_succ j))

namespace Rows

variable {hs : Monotone s} {m : ℕ}
    (G : Rows k β f hs n (m+1)) (ex : ExactTiles k f hs n)

include ex in
theorem corner (i j : ℕ) (hn : j ≤ n) (hw : j = i+(m+2)) :
    ∃ F : Slice k β f s i j,
      Fits hs (G.get i (j-1) (by omega) (by omega) (by omega)) F le_rfl (by omega) ∧
      Fits hs (G.get (i+1) j (by omega) hn (by omega)) F (Nat.le_succ i) le_rfl := by
  cases j with
  | zero => omega
  | succ j =>
    have hl : Fits hs (G.get (i+1) j (by omega) (by omega) (by omega))
        (G.get i j (by omega) (by omega) (by omega)) (Nat.le_succ i) le_rfl := by
      cases j with
      | zero => omega
      | succ w => exact (G.link i w (by omega) (by omega) (by omega)).2
    have hr := (G.link (i+1) j (by omega) hn (by omega)).1
    exact tile (by omega : i < j) hl hr (ex i j (by omega) hn)

/-- Add one row to the triangle. -/
def expand (ex : ExactTiles k f hs n) : Rows k β f hs n (m+2) where
  get i j h hn hw :=
    if hd : j ≤ i+(m+1) then G.get i j h hn hd
    else (G.corner ex i j hn (by omega)).choose
  link := by
    intro i j h hn hw
    by_cases g : j+1 ≤ i+(m+1)
    · simp only [dite_eq_left g,dite_eq_left (show j ≤ i+(m+1) by omega),
        dite_eq_left (show j+1 ≤ i+1+(m+1) by omega)]
      exact G.link i j h hn g
    simp only [dite_eq_right g,dite_eq_left (show j ≤ i+(m+1) by omega),
      dite_eq_left (show j+1 ≤ i+1+(m+1) by omega)]
    exact (G.corner ex i (j+1) hn (by omega)).choose_spec

/-- From the level-set zigzag to the full triangle. -/
def fill (G₁ : Rows k β f hs n 1) (ex : ExactTiles k f hs n) :
    ∀ w, Rows k β f hs n (w+1)
  | 0 => G₁
  | w+1 => (fill G₁ ex w).expand ex

end Rows

end TopComb.Pyramid
