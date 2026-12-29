module

public import TopComb.WheelPartitions.Fibers

/-!
# Oriented lines and their partners

The angle of the second normal ranges over a closed semicircle.
Changing the first normal to the second and the second to the
negative of the first implements one cyclic shift.
-/

@[expose] public section
noncomputable section

open Set Real
open scoped RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

/-- Unit normals in the plane. -/
abbrev Normal := Metric.sphere (0 : Plane) 1

/-- Two normals are separated by an angle in the upper semicircle. -/
abbrev Angle := Icc (0 : ℝ) π

theorem normal_connected : ConnectedSpace Normal := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one

theorem unit (n : Normal) : ‖n.val‖ = 1 := by
  simp

theorem unit_ne (n : Normal) : n.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unit]; norm_num)

/-- Positive right-angle rotation. -/
def perp (u : Plane) : Plane := !₂[-u 1, u 0]

theorem norm_perp (u : Plane) : ‖perp u‖ = ‖u‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, perp, add_comm]

theorem inner_perp (u : Plane) : ⟪u, perp u⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, perp]
  ring

/-- The second unit normal. -/
def turn (n : Normal) (c : Angle) : Normal :=
  ⟨cos c.val • n.val + sin c.val • perp n.val, by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_perp, norm_smul,
      norm_smul, norm_perp, unit, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
      sq_abs, sq_abs]
    linarith [sin_sq_add_cos_sq c.val]⟩

theorem continuous_turn : Continuous (fun p : Normal × Angle => turn p.1 p.2) := by
  have h : Continuous perp := by
    change Continuous ((WithLp.toLp 2) ∘ (fun u : Plane => ![-u 1, u 0]))
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  unfold turn
  fun_prop

/-- The two endpoints of the parameter interval. -/
def start : Angle := ⟨0, le_rfl, pi_pos.le⟩
/-- Antipodal endpoint. -/
def finish : Angle := ⟨π, pi_pos.le, le_rfl⟩

theorem turn_start (n : Normal) : (turn n start).val = n.val := by simp [turn, start]
theorem turn_finish (n : Normal) : (turn n finish).val = -n.val := by simp [turn, finish]

/-- Angle to the opposite of the first normal. -/
def supplement (c : Angle) : Angle := ⟨π - c.val, sub_nonneg.mpr c.property.2,
  sub_le_self _ c.property.1⟩

theorem turn_twice (n : Normal) (c : Angle) :
    (turn (turn n c) (supplement c)).val = -n.val := by
  ext i
  fin_cases i <;> simp [turn, supplement, perp, cos_pi_sub, sin_pi_sub]
  · linear_combination - (n.val 0) * sin_sq_add_cos_sq c.val
  · linear_combination - (n.val 1) * sin_sq_add_cos_sq c.val

theorem compare_turn (n : Normal) {c e : Angle} (p : Plane) :
    sin e.val * ⟪(turn n c).val, p⟫ - sin c.val * ⟪(turn n e).val, p⟫ =
      sin (e.val - c.val) * ⟪n.val, p⟫ := by
  simp only [turn, inner_add_left, real_inner_smul_left, sin_sub]
  ring

end TopComb.WheelPartitions.Cobweb
