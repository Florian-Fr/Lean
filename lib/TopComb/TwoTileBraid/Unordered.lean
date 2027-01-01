module

public import TopComb.TwoTileBraid.Motion

/-!
# Two unlabeled squares and the circle

The centering homotopy descends to the orbit space and the quotient
of directions by label exchange is a circle.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Complex
open scoped Classical

namespace TopComb.TwoTileBraid

variable {w h : ℕ}

open ContinuousMap

theorem center_swap (z : Rim) (i : Fin 2) :
    (center (opposite z)).val i = (center z).val (Equiv.swap (0 : Fin 2) 1 i) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    simp [center,opposite,anchor,sub_eq_add_neg]

/-- The two by two board retracts onto the space of unoriented directions. -/
def lines : UC 2 1 1 ≃ₕ Line where
  toFun := descend direction (by
    rintro x y ⟨e,he⟩
    exact (angle_eq _ _).mpr (equivariance x y e he).1)
  invFun := descend center (by
    intro z u he
    rcases (angle_eq z u).mp he with rfl|rfl
    · exact ⟨Equiv.refl _,fun _ => rfl⟩
    exact ⟨Equiv.swap 0 1,center_swap u⟩)
  left_inv := by
    refine ⟨descendMotion _ _ _ _ motion ?_⟩
    rintro t x y ⟨e,he⟩
    refine ⟨e,fun i => ?_⟩
    change shift t x i = shift t y (e i)
    simp only [shift,PuzzleStability.segment,(equivariance x y e he).2 i,he i]
  right_inv := by
    apply (show ∀ {f g : C(Line,Line)}, f = g → Homotopic f g from
      fun {_ _} e => e ▸ Homotopic.refl _)
    apply ContinuousMap.ext
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (section_eq x)

/-- The exceptional two-vacancy board mentioned after Theorem 1.3. -/
def small : UC 2 1 1 ≃ₕ Circle := lines.trans lineCircle.toHomotopyEquiv

end TopComb.TwoTileBraid
