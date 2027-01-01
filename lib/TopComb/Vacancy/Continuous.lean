module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

public import TopComb.Vacancy.Compact
public import TopComb.GridWire.Main
public import TopComb.SquareSnap.Quotient

/-!
# The continuous one-vacancy fundamental group

Theorem 1.2 of Alvarado-Garduño, González and Kahle, arXiv:2504.12201v2.
All basepoints are allowed. The parameters p and q are the board
side lengths minus one.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire
open scoped Classical

namespace TopComb.Vacancy

variable {p q n : ℕ}

open CategoryTheory ContinuousMap

/-- Homotopy equivalences induce isomorphisms on the vertex groups. -/
def induced {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let F := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor
  let v := FundamentalGroupoid.mk x
  apply MulEquiv.ofBijective (F.mapEnd v)
  constructor
  · intro a b h
    exact CategoryTheory.End.ext (F.map_injective (congrArg CategoryTheory.End.asHom h))
  intro a
  obtain ⟨b,hb⟩ := F.map_surjective a.asHom
  exact ⟨⟨b⟩,CategoryTheory.End.ext hb⟩

/-- The continuous space of unordered square configurations with one
vacancy has the homotopy type of the grid. -/
def equivalence (h : n+1 = (p+1)*(q+1)) : UC n p q ≃ₕ ↥(Wire p q) :=
  (unordered n p q).symm.trans (vacancyHomeo h).toHomotopyEquiv

/-- The one-vacancy braid group is free, with one generator per unit face. -/
def fundamental (h : n+1 = (p+1)*(q+1)) (x : UC n p q) :
    FundamentalGroup (UC n p q) x ≃* FreeGroup (Fin (p*q)) :=
  (induced (equivalence h) x).trans (GridWire.fundamental _)

/-- Theorem 1.2 in terms of the side lengths of the original rectangle. -/
def theorem12 (w h : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (x : UC (w*h-1) (w-1) (h-1)) :
    FundamentalGroup (UC (w*h-1) (w-1) (h-1)) x ≃*
      FreeGroup (Fin ((w-1)*(h-1))) := by
  apply fundamental _ x
  have : 1 ≤ w*h := Nat.mul_pos (by omega) (by omega)
  rw [Nat.sub_add_cancel this,Nat.sub_add_cancel (by omega : 1 ≤ w),
    Nat.sub_add_cancel (by omega : 1 ≤ h)]

end TopComb.Vacancy
