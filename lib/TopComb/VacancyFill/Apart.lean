module

public import TopComb.VacancyFill.Interval

/-!
# Separation of the moving center from the stationary sites

Every grid site other than the endpoints is separated by a whole
grid interval from the moving center. Repeated endpoints are allowed.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire Finset
open scoped Classical

namespace TopComb.VacancyFill

variable {p q n : ℕ} {u v w : Site p q} {x y : Pt}

/-- Separation condition on square centers in the cubical model. -/
def Apart (x y : Pt) : Prop :=
  GridSep x.1 y.1 ∨ GridSep y.1 x.1 ∨ GridSep x.2 y.2 ∨ GridSep y.2 x.2

theorem Apart.symm (h : Apart x y) : Apart y x := by
  rcases h with h|h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr h))
  exact .inr (.inr (.inl h))

private theorem enclosed {a b t : ℕ} {z : ℝ} (ha : (a : ℝ) ≤ z) (hb : z ≤ b)
    (h₁ : ¬GridSep z t) (h₂ : ¬GridSep t z) : a ≤ t ∧ t ≤ b := by
  constructor
  · by_contra! h
    exact h₂ ⟨t,le_rfl,le_trans (by exact_mod_cast h : (t : ℝ)+1 ≤ a) ha⟩
  by_contra! h
  exact h₁ ⟨b,hb,by exact_mod_cast (show b+1 ≤ t from h)⟩

theorem apart (hs : Short u v) (hx : Inside u v x) (hu : w ≠ u) (hv : w ≠ v) :
    Apart x (xy w) := by
  unfold Apart
  by_contra! hd
  have ha := enclosed hx.1.1 hx.1.2 hd.1 hd.2.1
  have hb := enclosed hx.2.1 hx.2.2 hd.2.2.1 hd.2.2.2
  have h₀ : (ofLex w).1.val ≠ (ofLex u).1.val ∨ (ofLex w).2.val ≠ (ofLex u).2.val := by
    by_contra! he
    exact hu (ofLex.injective (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
  have h₁ : (ofLex w).1.val ≠ (ofLex v).1.val ∨ (ofLex w).2.val ≠ (ofLex v).2.val := by
    by_contra! he
    exact hv (ofLex.injective (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
  unfold Short at hs
  omega

theorem stationary (v : Site p q) : Inside v v (xy v) :=
  ⟨⟨le_rfl,le_rfl⟩,le_rfl,le_rfl⟩

theorem trivial_edge (v : Site p q) : Short v v :=
  ⟨Nat.le_succ _,Nat.le_succ _,Or.inl rfl⟩

/-- Replace only the upper endpoint by the reflection of the specified
vacancy across the midpoint of the interval. -/
def shift (u v : Site p q) (x : Pt) (w : Site p q) : Pt :=
  xy w + if w = v then xy u - x else 0

theorem fixed (hw : w ≠ v) : shift u v x w = xy w := by
  rw [shift,ite_eq_right hw,add_zero]

theorem shift_top (hx : Inside u v x) : Inside u v (shift u v x v) := by
  rw [shift,ite_eq_left rfl]
  exact hx.reflect

theorem shift_base (hx : Inside u v x) : shift u v x u = xy u := by
  by_cases h : u = v
  · subst v
    have e : x = xy u := Prod.ext (le_antisymm hx.1.2 hx.1.1) (le_antisymm hx.2.2 hx.2.1)
    rw [shift,ite_eq_left rfl,e,sub_self,add_zero]
  exact fixed h

theorem shift_box (hx : Inside u v x) (w : Site p q) : Box p q (shift u v x w) := by
  by_cases h : w = v
  · subst w
    exact (shift_top hx).box
  rw [fixed h]
  exact site_box w

theorem shift_apart (hs : Short u v) (hx : Inside u v x) {z w : Site p q}
    (hz : z ≠ u) (hw : w ≠ u) (hzw : z ≠ w) :
    Apart (shift u v x z) (shift u v x w) := by
  by_cases h : z = v
  · subst z
    rw [fixed hzw.symm]
    exact apart hs (shift_top hx) hw hzw.symm
  rw [fixed h]
  by_cases g : w = v
  · subst w
    exact (apart hs (shift_top hx) hz h).symm
  rw [fixed g]
  exact apart (trivial_edge _) (stationary _) hzw.symm hzw.symm

end TopComb.VacancyFill
