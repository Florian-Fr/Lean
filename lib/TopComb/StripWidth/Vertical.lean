module

public import TopComb.StripWidth.Horizontal

/-!
# Vertical separation in an infinite strip

An affine ramp of slope D = 2(h+1) on each level sends a vertical
separation of at least 1 − 1/D to a separation of at least one.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability unitInterval Finset

namespace TopComb.StripWidth

variable {h : ℕ} {x y : ℝ}

/-- Horizontal stretch factor. -/
def scale (h : ℕ) := 2*((h : ℝ)+1)

theorem scale_ge (h : ℕ) : 1 ≤ scale h := by
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) h]

/-- The ramp at level i. -/
def layer (h i : ℕ) (x : ℝ) :=
  weight 1 (scale h * (x-i) + 2*i - 2*h + 1)

/-- Bounded replacement of the vertical coordinate. -/
def liftY (h : ℕ) (x : ℝ) := ∑ i ∈ Finset.range h, layer h i x

theorem liftY_bounds (h : ℕ) (x : ℝ) : 0 ≤ liftY h x ∧ liftY h x ≤ h := by
  refine ⟨sum_nonneg fun _ _ => weight_nonneg _ _,?_⟩
  have he : liftY h x ≤ ∑ _ ∈ Finset.range h, (1:ℝ) :=
    sum_le_sum fun _ _ => min_le_left _ _
  simpa using he

theorem liftY_step (hx : 0 ≤ x) (hy : y ≤ h)
    (hd : scale h - 1 ≤ scale h * (y-x)) : liftY h x + 1 ≤ liftY h y := by
  have hs := zero_le_one.trans (scale_ge h)
  cases h with
  | zero =>
    simp [scale] at hd hy
    linarith
  | succ k =>
    have ha : layer (k+1) 0 y = 1 := by
      apply weight_one zero_lt_one
      have hu := mul_nonneg hs hx
      unfold scale at *
      push_cast at *
      linarith
    have hb : layer (k+1) k x = 0 := by
      have hu := mul_le_mul_of_nonneg_left hy hs
      have hv : scale (k+1) * (x-k) + 2*k - 2*(↑(k+1 : ℕ) : ℝ) + 1 ≤ 0 := by
        unfold scale at *
        push_cast at *
        linarith
      simp only [layer,weight,div_one,max_eq_left hv,min_eq_right zero_le_one]
    have hc : ∑ i ∈ Finset.range k, layer (k+1) i x ≤
        ∑ i ∈ Finset.range k, layer (k+1) (i+1) y := by
      refine sum_le_sum fun i _ => weight_mono zero_lt_one ?_
      rw [Nat.cast_succ i]
      linarith
    unfold liftY
    rw [sum_range_succ,sum_range_succ' (fun i => layer (k+1) i y),ha,hb,add_zero]
    exact add_le_add_left hc _

/-- Return to the original vertical coordinate along a straight segment. -/
def back (t : I) (h : ℕ) (y : ℝ) := blend t (liftY h y) y

theorem back_bounds (t : I) (hy : 0 ≤ y ∧ y ≤ h) :
    0 ≤ back t h y ∧ back t h y ≤ h := by
  have ht := sub_nonneg.mpr t.property.2
  unfold back blend
  obtain ⟨hl,hu⟩ := liftY_bounds h y
  refine ⟨add_nonneg (mul_nonneg ht hl) (mul_nonneg t.property.1 hy.1),?_⟩
  linarith [mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_left hy.2 t.property.1]

theorem back_step (t : I) (hx : 0 ≤ x) (hy : y ≤ h) {b : ℝ} (hb : b ≤ 1)
    (hd : scale h - 1 ≤ scale h * (y-x)) (he : b ≤ y-x) :
    b ≤ back t h y - back t h x := by
  have hs : b ≤ liftY h y - liftY h x := by linarith [liftY_step hx hy hd]
  unfold back blend
  linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr t.property.2),
    mul_le_mul_of_nonneg_left he t.property.1]

theorem back_abs (t : I) (hx : 0 ≤ x ∧ x ≤ h) (hy : 0 ≤ y ∧ y ≤ h) {b : ℝ}
    (hb : b ≤ 1) (hd : scale h - 1 ≤ scale h * |y-x|) (he : b ≤ |y-x|) :
    b ≤ |back t h y - back t h x| := by
  rcases le_total x y with ha | ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hd he
    exact (back_step t hx.1 hy.2 hb hd he).trans (le_abs_self _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ha)] at hd he
  rw [abs_sub_comm]
  exact (back_step t hy.1 hx.2 hb hd he).trans (le_abs_self _)

end TopComb.StripWidth
