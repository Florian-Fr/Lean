module

public import TopComb.GraphConstancy.Glue

/-!
# Homotopy equivalences given by the actual inclusions

The inclusion into the larger subset is a homotopy equivalence.
Whenever the larger set adds no points the same statement follows
from the identity.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TopComb.ThinBands TopComb.ZigzagDistance
open CategoryTheory AlgebraicTopology TauCeti
open scoped ContinuousMap Classical

universe u

namespace TopComb.GraphConstancy

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ}
    {a b c : ℝ} {A B : Set X}

/-- The inclusion itself is the forward map of a homotopy equivalence. -/
def RegularInclusion (h : A ⊆ B) := ∃ e : A ≃ₕ B, e.toFun = ContinuousMap.inclusion h

theorem regular_equal (h : A ⊆ B) (hb : B ⊆ A) : RegularInclusion h := by
  obtain rfl := Subset.antisymm h hb
  exact ⟨ContinuousMap.HomotopyEquiv.refl _,rfl⟩

namespace Patch

variable [T2Space X] (P : Patch f a b c A B)

/-- Retraction onto the original closed subset. -/
def back : C(B,A) where
  toFun x := ⟨P.moveOn (0,x),P.move_zero x⟩
  continuous_toFun :=
    (P.continuous_move.comp ((continuous_const (y := (0 : unitInterval))).prodMk
      continuous_id)).subtype_mk _

theorem back_inclusion (h : A ⊆ B) :
    P.back.comp (ContinuousMap.inclusion h) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (P.move_fixed (0,ContinuousMap.inclusion h x) x.property)

/-- Inclusion after retraction is homotopic to the identity through maps
of the larger closed subset. -/
def homotopy (h : A ⊆ B) :
    ((ContinuousMap.inclusion h).comp P.back).Homotopy (ContinuousMap.id B) where
  toFun z := ⟨P.moveOn z,P.move_mem z⟩
  continuous_toFun := P.continuous_move.subtype_mk _
  map_zero_left _ := rfl
  map_one_left x := Subtype.ext (P.move_one x)

include P in
theorem regular (h : A ⊆ B) : RegularInclusion h := by
  refine ⟨⟨ContinuousMap.inclusion h,P.back,?_,⟨P.homotopy h⟩⟩,rfl⟩
  rw [P.back_inclusion h]

end Patch

end TopComb.GraphConstancy
