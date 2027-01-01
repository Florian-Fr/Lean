module

public import TopComb.TwoTileBraid.Unordered
public import TopComb.StripWidth.Plane
public import TopComb.StripWidth.Main
public import TopComb.SquareBraids.Words
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# The two-square case of the right-angled braid group theorem

Alvarado-Garduño, González and Kahle, Theorem 1.5 for two particles.
The group computation uses centering and the fundamental group of
the circle. It applies at every basepoint of every rectangle with
both side lengths at least two.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Complex
open scoped Classical

namespace TopComb.TwoTileBraid

variable {w h : ℕ}

open TopComb.SquareBraids ContinuousMap

/-- The right-angled presentation on one generator has no relators. -/
theorem no_relations : raWords 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨i,j,hi,hij,hj,_⟩
  omega

/-- The one-generator right-angled Artin group is infinite cyclic. -/
def cyclic : RightAngled 1 ≃* Multiplicative ℤ := by
  letI : Unique (Index 1) := ⟨⟨⟨1,le_rfl,le_rfl⟩⟩,fun i =>
    Subtype.ext (le_antisymm i.property.2 i.property.1)⟩
  have he : Subgroup.normalClosure (raWords 1) = ⊥ := by
    rw [no_relations,Subgroup.normalClosure_empty]
  exact ((QuotientGroup.quotientMulEquivOfEq he).trans QuotientGroup.quotientBot).trans
    FreeGroup.mulEquivIntOfUnique

/-- All rectangles admitting a two by two subboard have the same two-particle homotopy type. -/
def rectangle (hw : 1 ≤ w) (hh : 1 ≤ h) : UC 2 w h ≃ₕ Circle :=
  ((StripWidth.plane (n:=2) (w:=w) (h:=h) (by omega) (by omega)).trans
    (StripWidth.plane (n:=2) (w:=1) (h:=1) le_rfl le_rfl).symm).trans small

/-- At any basepoint the two-square braid group is infinite cyclic. -/
def integer (hw : 1 ≤ w) (hh : 1 ≤ h) (x : UC 2 w h) :
    FundamentalGroup (UC 2 w h) x ≃* Multiplicative ℤ :=
  (Vacancy.induced (rectangle hw hh) x).trans (Circle.fundamentalGroupMulEquiv _)

/-- Theorem 1.5 for two squares, with the physical width p. -/
def theorem15 (p : ℕ) (hp : 2 ≤ p) (x : UC 2 (p-1) 1) :
    FundamentalGroup (UC 2 (p-1) 1) x ≃* RightAngled (2-1) :=
  (integer (by omega) le_rfl x).trans cyclic.symm

end TopComb.TwoTileBraid
