module

public import TopComb.FastReduction.Bound

/-!
# Inherited and current columns

First reduce the inherited columns. Apply their pivot panel to all
columns born at the current grade. Only the labels selected by the
second pass are part of the output.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

variable [AddCommGroup V] [Module k V] (f : V →ₗ[k] W)
open TopComb.TowerAlgorithm.Elimination

/-- Perform both reductions at one grade, including a square product
to eliminate the first set of pivots in the second set of columns. -/
def two (d : ℕ) (l m : List V) : Set V × Bill :=
  let x := solve B d 1 (feed B f [] l)
  let y := solve B d 1 (batch B (2^d) 1 x.panel (feed B f [] m))
  (y.kept, (x.bill.plus y.bill).plus (Bill.tile (2^d) 1))

theorem two_eq (d : ℕ) (l m : List V)
    (hl : l.length ≤ 2^d) (hm : m.length ≤ 2^d) (hr : Nat.card ι ≤ 2^d) :
    (two B f d l m).1 = (run B (run B [] f l).pivots f m).kept := by
  have h : Nat.card ι ≤ 1*2^d := by simpa
  have he := solve_agrees B f d 1 [] l hl h
  unfold two
  dsimp only
  rw [feed_batch B f [] m l _ he (width B _ _ _) hm h]
  exact (solve_agrees B f d 1 _ m hm h).2

theorem two_weight (d : ℕ) (l m : List V) (hr : Nat.card ι ≤ 2^d)
    {ω : ℝ} (hω : 2 < ω) :
    (two B f d l m).2.weight ω ≤ (2 * factor ω + 5) * ((2^d : ℕ) : ℝ)^ω := by
  have h : Nat.card ι ≤ 1*2^d := by simpa
  have hc (t : List (V × W)) :
      (solve B d 1 t).bill.weight ω ≤ factor ω * ((2^d : ℕ) : ℝ)^ω := by
    simpa using solve_cost B d 1 le_rfl h t hω
  unfold two
  dsimp only
  rw [Bill.weight_plus,Bill.weight_plus,Bill.weight_tile,Nat.cast_one,one_mul]
  refine (add_le_add_left (add_le_add (hc _) (hc _)) _).trans ?_
  linarith only [Bill.square_le hω.le (show 1 ≤ (2:ℕ)^d from Nat.one_le_pow _ _ (by decide))]

end TopComb.FastReduction
