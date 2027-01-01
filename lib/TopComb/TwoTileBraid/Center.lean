module

public import TopComb.TwoTileBraid.Pair

/-!
# Centered pairs

Each displacement on the square boundary has a centered representative.
Label exchange acts on the displacements by negation.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Complex
open scoped Classical

namespace TopComb.TwoTileBraid

variable {w h : ℕ}

/-- Choose the two centers symmetrically about the board center. -/
def anchor (z : Rim) (i : Fin 2) : Pt :=
  if i = 0 then ((1-z.val.re)/2,(1-z.val.im)/2)
  else ((1+z.val.re)/2,(1+z.val.im)/2)

theorem anchor_box (z : Rim) (i : Fin 2) : Box 1 1 (anchor z i) := by
  have hu := z.property.le
  rw [size,max_le_iff,abs_le,abs_le] at hu
  unfold anchor
  split <;> simp only [Box,Nat.cast_one] <;> constructor <;> constructor <;> linarith

theorem delta_anchor (z : Rim) : delta (anchor z) = z.val := by
  apply Complex.ext <;> simp [anchor,delta] <;> ring

/-- Continuous section of the oriented displacement map. -/
def center : C(Rim,Board 2 1 1) where
  toFun z := ⟨anchor z,anchor_box z,(fits _ (anchor_box z)).mpr
    (by rw [delta_anchor]; exact z.property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i = 0 <;> simp only [anchor,hi,ite_true,ite_false] <;> fun_prop

theorem section_eq (z : Rim) : direction (center z) = z := Subtype.ext (delta_anchor z)

theorem equivariance (x y : Board 2 1 1) (e : Equiv.Perm (Fin 2))
    (he : ∀ i, x.val i = y.val (e i)) :
    (direction x = direction y ∨ direction x = opposite (direction y)) ∧
      ∀ i, (center (direction x)).val i = (center (direction y)).val (e i) := by
  have ha : (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
    have := e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    omega
  rcases ha with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · have hd : direction x = direction y := by
      apply Subtype.ext
      change delta x.val = delta y.val
      simp only [delta,he,h₀,h₁]
    refine ⟨.inl hd,fun i => ?_⟩
    rw [hd]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [h₀,h₁]
  have hd : direction x = opposite (direction y) := by
    apply Subtype.ext
    change delta x.val = -delta y.val
    apply Complex.ext <;> simp [delta,he,h₀,h₁]
  refine ⟨.inr hd,fun i => ?_⟩
  rw [hd]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    simp [center,anchor,opposite,h₀,h₁,sub_eq_add_neg]

end TopComb.TwoTileBraid
