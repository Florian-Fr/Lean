module

public import TopComb.PuzzleStability.Deformation

/-!
# Ordered rightmost labels

The continuous ranking homotopy preserves the locus with the
specified labels rightmost in the given order. Its initial endpoint
puts these labels against the right face.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

variable {m : ℕ} (l : Fin m ↪ Fin n)

/-- The marked labels maximize the horizontal coordinate and are ordered top to bottom. -/
def Rightmost (p : Layout n) :=
  (∀ i j, (p j).1 ≤ (p (l i)).1) ∧ ∀ i j, i < j → (p (l j)).2 < (p (l i)).2

/-- Point configurations with prescribed ordered rightmost labels. -/
abbrev MarkedPoints := {p : Points n // Rightmost l p.val}

/-- Square configurations with prescribed ordered rightmost labels. -/
abbrev MarkedBoard (w h : ℕ) := {p : Squares n w h // Rightmost l p.val}

/-- The inclusion for the two marked configuration spaces. -/
def marked (w h : ℕ) : C(MarkedBoard l w h,MarkedPoints l) where
  toFun p := ⟨inclusion n w h p.val,p.property⟩
  continuous_toFun :=
    ((inclusion n w h).continuous.comp continuous_subtype_val).subtype_mk _

theorem axis_max {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) (i : Fin n)
    (hi : ∀ j, x j ≤ x i) : axis r x i = -(1/2 : ℝ) := by
  have he (j : Fin n) : weight r (x j - x i) = 0 := by
    have hu := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hi j)) hr.le
    rw [weight,max_eq_left hu,min_eq_right zero_le_one]
  simp [axis,he]

theorem motion_marked (t : I) (p : Points n) (hp : Rightmost l p.val) :
    Rightmost l (motion t p) := by
  let x := fun i => (p.val i).1
  let y := fun i => (p.val i).2
  constructor
  · intro i j
    change mix t _ x j ≤ mix t _ x (l i)
    have hx := (axis_inside le_rfl (radius p) x j).2
    rw [mix,mix,axis_max (radius_pos p) x (l i) (hp.1 i)]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (hp.1 i j) t.property.1)
  intro i j hij
  have hgap := radius_gap p (l.injective.ne hij.ne)
  have hx := le_antisymm (hp.1 j (l i)) (hp.1 i (l j))
  have hy : radius p ≤ y (l i) - y (l j) := by
    rw [gap,hx,sub_self,abs_zero,max_eq_right (abs_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr (hp.2 i j hij).le)] at hgap
    exact hgap
  exact sub_pos.mp ((radius_pos p).trans_le
    (mix_step t y (l i) (l j) (radius_pos p) le_rfl (radius_le p) hy))

theorem right_face (p : MarkedPoints l) (i : Fin m) :
    (motion 0 p.val (l i)).1 = -(1/2 : ℝ) := by
  simp only [motion,mix_zero]
  exact axis_max (radius_pos p.val) _ _ (p.property.1 i)

end TopComb.PuzzleStability
