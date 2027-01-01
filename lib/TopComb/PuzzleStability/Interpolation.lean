module

public import TopComb.PuzzleStability.Axis
public import TopComb.PuzzleStability.Radius

/-!
# An interpolation preserving required separations

Interpolation uses a common positive separation scale for both
coordinates. Any pair meeting the required distance in either
coordinate meets it in that coordinate throughout the path.
-/

@[expose] public section

noncomputable section

open Finset Set unitInterval

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

/-- Interpolate in one coordinate between its continuous rank and its original value. -/
def mix (t : I) (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  (1 - (t:ℝ)) * axis r x i + t.val * x i

theorem mix_zero (r : ℝ) (x : Fin n → ℝ) (i : Fin n) : mix 0 r x i = axis r x i := by
  simp [mix]

theorem mix_one (r : ℝ) (x : Fin n → ℝ) (i : Fin n) : mix 1 r x i = x i := by
  simp [mix]

theorem mix_inside (hw : n ≤ w) (t : I) (r : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hi : Inside w (x i)) : Inside w (mix t r x i) := by
  obtain ⟨ha,hb⟩ := axis_inside hw r x i
  obtain ⟨hc,hd⟩ := hi
  have ht := sub_nonneg.mpr t.property.2
  unfold Inside mix
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha ht,mul_le_mul_of_nonneg_left hc t.property.1]
  linarith [mul_le_mul_of_nonneg_left hb ht,mul_le_mul_of_nonneg_left hd t.property.1]

theorem mix_step (t : I) {r b : ℝ} (x : Fin n → ℝ) (i j : Fin n)
    (hr : 0 < r) (hb : r ≤ b) (hu : b ≤ 1) (h : b ≤ x i - x j) :
    b ≤ mix t r x i - mix t r x j := by
  have ha := hu.trans (axis_step x i j hr (hb.trans h))
  unfold mix
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.property.2),
    mul_le_mul_of_nonneg_left h t.property.1]

theorem mix_abs (t : I) {r b : ℝ} (x : Fin n → ℝ) (i j : Fin n)
    (hr : 0 < r) (hb : r ≤ b) (hu : b ≤ 1) (h : b ≤ |x i - x j|) :
    b ≤ |mix t r x i - mix t r x j| := by
  rw [abs_eq_max_neg] at h ⊢
  rcases le_max_iff.mp h with ha | ha
  · exact le_max_of_le_left (mix_step t x i j hr hb hu ha)
  rw [neg_sub] at ha ⊢
  exact le_max_of_le_right (mix_step t x j i hr hb hu ha)

/-- Both coordinates use the scale of the point configuration. -/
def motion (t : I) (p : Points n) : Layout n := fun i =>
  (mix t (radius p) (fun j => (p.val j).1) i,mix t (radius p) (fun j => (p.val j).2) i)

theorem motion_gap (t : I) (p : Points n) (i j : Fin n) {b : ℝ}
    (hb : radius p ≤ b) (hu : b ≤ 1) (hd : b ≤ gap (p.val i) (p.val j)) :
    b ≤ gap (motion t p i) (motion t p j) := by
  rcases le_max_iff.mp hd with h | h
  · exact le_max_of_le_left
      (mix_abs t (fun j => (p.val j).1) i j (radius_pos p) hb hu h)
  exact le_max_of_le_right
    (mix_abs t (fun j => (p.val j).2) i j (radius_pos p) hb hu h)

theorem motion_one (p : Points n) : motion 1 p = p.val := by
  funext i
  simp [motion,mix_one]

theorem motion_point (t : I) (p : Points n) : Function.Injective (motion t p) :=
  distinct fun i j h => (radius_pos p).trans_le
    (motion_gap t p i j le_rfl (radius_le p) (radius_gap p h))

end TopComb.PuzzleStability
