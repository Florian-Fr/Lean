module

public import TopComb.SquareSnap.Equivalence
public import TopComb.SquareSnap.Cells

/-!
# Identifying both rectangle conventions

Shift and reflect the coordinates of the center rectangle to obtain
the ordered open-square space in the convention of arXiv:2602.21300.
The inclusion of the cubical model is a homotopy equivalence.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability ContinuousMap

namespace TopComb.SquareSnap

variable {n w h : ℕ}

/-- Center coordinates measured inward from the north-east corner. -/
def inward (x : Pt) : Pt := (-(1/2:ℝ)-x.1,-(1/2:ℝ)-x.2)

theorem twice (x : Pt) : inward (inward x) = x := by
  ext <;> simp [inward]

theorem inward_continuous : Continuous inward := by unfold inward; fun_prop

theorem inside_iff (x : ℝ) : Inside (w+1) (-(1/2:ℝ)-x) ↔ 0 ≤ x ∧ x ≤ w := by
  unfold Inside
  rw [Nat.cast_succ]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem fits_iff (p : Fin n → Pt) :
    Fits (w+1) (h+1) (inward ∘ p) ↔ (∀ i, Box w h (p i)) ∧ ∀ i j, i ≠ j →
      (p i).1+1 ≤ (p j).1 ∨ (p j).1+1 ≤ (p i).1 ∨
      (p i).2+1 ≤ (p j).2 ∨ (p j).2+1 ≤ (p i).2 := by
  have he (x y : ℝ) : 1 ≤ (-(1/2)-x) - (-(1/2)-y) ↔ x+1 ≤ y := by
    constructor <;> intro h <;> linarith
  simp only [Fits,Function.comp_apply,inward,inside_iff,Box,gap_iff,he]

/-- The homeomorphism between the two conventions on ordered centers. -/
def coordinates (n w h : ℕ) : Board n w h ≃ₜ Squares n (w+1) (h+1) where
  toFun p := ⟨_,(fits_iff p.val).mpr p.property⟩
  invFun p := ⟨_,(fits_iff (inward ∘ p.val)).mp (by
    have he : inward ∘ (inward ∘ p.val) = p.val := funext fun _ => twice _
    rw [he]
    exact p.property)⟩
  left_inv _ := Subtype.ext (funext fun _ => twice _)
  right_inv _ := Subtype.ext (funext fun _ => twice _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => inward_continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => inward_continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)

/-- The homotopy equivalence part of Proposition 2.6 of arXiv:2602.21300. -/
def squareEquiv (n w h : ℕ) : Discrete n w h ≃ₕ Squares n (w+1) (h+1) :=
  (ordered n w h).trans (coordinates _ _ _).toHomotopyEquiv

theorem square_forward (p : Discrete n w h) (i : Fin n) :
    (squareEquiv n w h p).val i = inward (p.val i) := rfl

end TopComb.SquareSnap
