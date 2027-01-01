module

public import TopComb.GridVacancy.Board
public import TopComb.GridVacancy.Deleted
public import TopComb.Vacancy.Continuous

/-!
# The two-vacancy braid group on a rectangle

Alvarado-Garduño, González and Kahle, introduction and Theorem 1.3.
The continuous unordered configuration space with two vacancies is
homotopy equivalent to the space of two distinct unordered points on
the grid graph. The group comparison applies at every basepoint.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

open TopComb.SquareBraids TopComb.GridWire TopComb.SquareSnap

variable {p q n : ℕ}

open ContinuousMap

theorem thin_grid (p q : ℕ) : Thin (grid p q) :=
  fun s hs => bound_graph s hs

/-- The discrete two-vacancy model with its quotient topology. -/
def vacancies (hc : n+2 = (p+1)*(q+1)) : UX n p q ≃ₜ UD (grid p q) 2 :=
  (crowded (by omega)).trans (duality (thin_grid p q) (hc.trans sites.symm))

/-- All rectangular boards with exactly two vacancies. -/
def twoHoles (hc : n+2 = (p+1)*(q+1)) :
    UC n p q ≃ₕ UTwo (grid p q) :=
  (unordered n p q).symm.trans
    ((vacancies hc).toHomotopyEquiv.trans (deleted (grid p q)))

/-- The index-two graph braid group, with no restriction on the
distance between its two distinct points. -/
def group (hc : n+2 = (p+1)*(q+1)) (x : UC n p q) :
    FundamentalGroup (UC n p q) x ≃*
      FundamentalGroup (UTwo (grid p q)) (twoHoles hc x) :=
  Vacancy.induced (twoHoles hc) x

/-- Two vacancies, in terms of the original side lengths. -/
def rectangle (w h : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    UC (w*h-2) (w-1) (h-1) ≃ₕ UTwo (grid (w-1) (h-1)) := by
  apply twoHoles
  have hwh : 2 ≤ w*h := le_trans (by decide : 2 ≤ 2*2) (Nat.mul_le_mul hw hh)
  rw [Nat.sub_add_cancel hwh,Nat.sub_add_cancel (show 1 ≤ w by omega),
    Nat.sub_add_cancel (show 1 ≤ h by omega)]

/-- The geometric reduction of Theorem 1.3 to a ladder graph. -/
def ladder (w : ℕ) (hw : 3 ≤ w) (x : UC (2*w-2) (w-1) 1) :
    FundamentalGroup (UC (2*w-2) (w-1) 1) x ≃*
      FundamentalGroup (UTwo (grid (w-1) 1)) (twoHoles (by omega) x) :=
  group (by omega) x

end TopComb.GridVacancy
