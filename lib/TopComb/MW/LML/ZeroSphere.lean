module

public import TopComb.Homotopy.Cube

@[expose] public section

/-!
# Coordinates for the zero-sphere

The boundary of the one-dimensional parameter cube consists of its two poles.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.ZeroSphere

open Set Metric

def pole (b : Bool) : Fin 1 → ℝ := fun _ => if b then 1 else -1

def side (x : Fin 1 → ℝ) : Bool := decide (x 0 = 1)

theorem pole_mem (b : Bool) : pole b ∈ CubeBd 1 := by
  rw [mem_sphere_zero_iff_norm]
  cases b
  · change ‖(fun _ : Fin 1 => (-1:ℝ))‖ = 1
    rw [pi_norm_const]; norm_num
  · change ‖(fun _ : Fin 1 => (1:ℝ))‖ = 1
    rw [pi_norm_const]; norm_num

theorem side_pole (b : Bool) : side (pole b) = b := by
  cases b <;> norm_num [side,pole]

theorem pole_side {x : Fin 1 → ℝ} (hx : x ∈ CubeBd 1) : pole (side x) = x := by
  have he : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim _ _)
  have h : |x 0| = 1 := by
    have hn := mem_sphere_zero_iff_norm.mp hx
    rw [← he,pi_norm_const,Real.norm_eq_abs] at hn
    exact hn
  rcases (abs_eq (by norm_num)).mp h with h | h
  · rw [← he]
    simp only [side,h,decide_true]; rfl
  · rw [← he]
    norm_num [side,h]; rfl

theorem pole_inj : Function.Injective pole := fun _ _ h => by
  simpa only [side_pole] using congrArg side h

/-- The zero-sphere is a finite set in the standard parameter space. -/
theorem finite : (CubeBd 1).Finite :=
  (Set.finite_range pole).subset (fun _ hx => ⟨_,pole_side hx⟩)

end TopComb.MW.LinearFrame.LML.ZeroSphere
