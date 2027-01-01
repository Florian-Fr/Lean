module

public import TopComb.SquareSnap.Quotient
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Directions for two squares

Normalize the relative displacement in the maximum norm. A direction
on the boundary of the unit square determines a centered configuration.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Complex
open scoped Classical

namespace TopComb.TwoTileBraid

variable {w h : ℕ}

/-- Maximum of the two coordinate lengths. -/
def size (z : ℂ) : ℝ := max |z.re| |z.im|

theorem size_pos {z : ℂ} (hn : z ≠ 0) : 0 < size z := by
  by_contra! he
  rw [size,max_le_iff] at he
  exact hn (Complex.ext (abs_nonpos_iff.mp he.1) (abs_nonpos_iff.mp he.2))

theorem size_scale {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : size (r • z) = r * size z := by
  simp [size,abs_mul,abs_of_nonneg hr,mul_max_of_nonneg _ _ hr]

theorem size_continuous : Continuous size := by unfold size; fun_prop

/-- Boundary of the square of radius one in the maximum norm. -/
abbrev Rim := {z : ℂ // size z = 1}

theorem nz (x : Rim) : x.val ≠ 0 := by
  intro hx
  have h := x.property
  simp [hx,size] at h

/-- Radial projection to the Euclidean circle. -/
def unit (x : Rim) : Circle :=
  ⟨‖x.val‖⁻¹ • x.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))])⟩

/-- Radial projection to the square boundary. -/
def radial (z : ℂ) (hz : z ≠ 0) : Rim :=
  ⟨(size z)⁻¹ • z,by
    rw [size_scale (inv_nonneg.mpr (size_pos hz).le),inv_mul_cancel₀ (size_pos hz).ne']⟩

/-- Identify the square of directions with a circle. -/
def circle : Rim ≃ₜ Circle where
  toFun := unit
  invFun z := radial z.val (Circle.coe_ne_zero z)
  left_inv x := by
    apply Subtype.ext
    change (size (‖x.val‖⁻¹ • x.val))⁻¹ • (‖x.val‖⁻¹ • x.val) = x.val
    rw [size_scale (by positivity),x.property,mul_one,inv_inv,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz x)),one_smul]
  right_inv z := by
    apply Subtype.ext
    change ‖(size z.val)⁻¹ • z.val‖⁻¹ • ((size z.val)⁻¹ • z.val) = z.val
    have hp := size_pos (Circle.coe_ne_zero z)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),Circle.norm_coe,
      mul_one,inv_inv,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  continuous_toFun := ((continuous_subtype_val.norm.inv₀
    (fun z => norm_ne_zero_iff.mpr (nz z))).smul continuous_subtype_val).subtype_mk _
  continuous_invFun := (((size_continuous.comp continuous_subtype_val).inv₀
    (fun z => (size_pos (Circle.coe_ne_zero z)).ne')).smul continuous_subtype_val).subtype_mk _

end TopComb.TwoTileBraid
