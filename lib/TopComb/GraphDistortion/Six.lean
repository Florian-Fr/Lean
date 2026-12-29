module

public import TopComb.GraphDistortion.Circle
import Mathlib.Tactic.Linarith

/-! # Six sites realizing the sharp circle threshold -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric Real

/-- Closed arcs and their corresponding sites in Figure 4, with zero at the
center of the large gap, and lengths measured in units of `π/3`. -/
def Zone (u t x a : ℝ) : Prop :=
  (0 ≤ x ∧ x ≤ t ∧ a = 3*u/2) ∨
  (t ≤ x ∧ x ≤ 3*u-t ∧ a = u/2+t) ∨
  (3*u-t ≤ x ∧ x ≤ 3*u ∧ a = 5*u/2) ∨
  (3*u ≤ x ∧ x ≤ 3*u+t ∧ a = 9*u/2) ∨
  (3*u+t ≤ x ∧ x ≤ 6*u-t ∧ a = 11*u/2-t) ∨
  (6*u-t ≤ x ∧ x ≤ 6*u ∧ a = 7*u/2)

variable {u t x y a b : ℝ}

theorem zone_bound (ht : u/2 < t) (ht' : t < u) (hx : Zone u t x a) :
    x ∈ Icc 0 (6*u) ∧ a ∈ Icc (u/2+t) (11*u/2-t) := by
  simp only [Zone,mem_Icc] at *
  grind

set_option maxHeartbeats 700000 in
theorem zone_dist (ht : u/2 < t) (ht' : t < u) (hx : Zone u t x a) (hy : Zone u t y b) :
    |min |x-y| (6*u-|x-y|) - min |a-b| (6*u-|a-b|)| ≤ 2*u := by
  rw [abs_le]
  have h₁ := abs_choice (x-y)
  have h₂ := abs_choice (a-b)
  have h₃ := min_choice |x-y| (6*u-|x-y|)
  have h₄ := min_choice |a-b| (6*u-|a-b|)
  have h₅ := abs_nonneg (x-y)
  have h₆ := abs_nonneg (a-b)
  have h₇ := min_le_left |x-y| (6*u-|x-y|)
  have h₈ := min_le_right |x-y| (6*u-|x-y|)
  have h₉ := min_le_left |a-b| (6*u-|a-b|)
  have h₁₀ := min_le_right |a-b| (6*u-|a-b|)
  unfold Zone at hx hy
  grind (splits := 24) only

end TopComb.GraphDistortion
