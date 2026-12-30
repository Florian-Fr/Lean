module

public import TopComb.GroupTheory.RotationGroup.Basic

/-!
# The determinant obstruction for Soberón's square

Section 2 of hexagon:2610.00484v1. The parameter `h` denotes the height of the square.
The last coordinate row of the rotation is `(r,s,t)`.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.RotationGroup

namespace TopComb.SphereTable

/-- Matrix of the four equations in (3). -/
def system (h r s t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![t, h*t, h*s-r, r;
     h*t, -t, s+h*r, s;
     h*s, h*r, 0, t;
     r, s, t, 0]

/-- Laplace expansion, before substituting either normalization. -/
theorem det_system (h r s t : ℝ) :
    (system h r s t).det = t^2 * (r^2+s^2+t^2) + h^2 * ((r^2+s^2-t^2)^2 - 4*(r*s)^2)
      + 2*h*(r*s)*(r^2-s^2) := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, submatrix_apply, Fin.succAbove, system]
  ring

/-- Equation (5). -/
theorem det_normalized {h r s t : ℝ} (hh : h^2 = 1/7) (hn : r^2+s^2+t^2 = 1) :
    (system h r s t).det = 1/7 + 3/7*t^2 + 4/7*t^4 - 4/7*(r*s)^2 +
      2*h*(r*s)*(r^2-s^2) := by
  rw [det_system, hh, hn, show r^2+s^2 = 1-t^2 by linarith]
  ring

/-- Uniform positivity in the range forced by the level-set equations. -/
theorem det_pos {h r s t : ℝ} (hh : h^2 = 1/7) (hn : r^2+s^2+t^2 = 1)
    (hp : (r*s)^2 < 1/64) : 0 < (system h r s t).det := by
  have hh' : |2*h| ≤ 1 := by nlinarith [sq_abs (2*h)]
  have hrs : |r*s| ≤ 1/8 := by nlinarith [sq_abs (r*s)]
  have hdiff : |r^2-s^2| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
  have hb : |2*h*(r*s)*(r^2-s^2)| ≤ 1*(1/8)*1 := by
    rw [abs_mul, abs_mul]
    gcongr
  rw [det_normalized hh hn]
  linarith [(abs_le.mp hb).1, sq_nonneg t, pow_nonneg (sq_nonneg t) 2,
    show 0 ≤ t^4 by positivity]

/-- Equations (3) imply vanishing of the determinant. -/
theorem det_zero {h r s t a b c : ℝ}
    (hx : a^2+b^2+c^2 = 1) (hz : r*a+s*b+t*c = 0)
    (h₁ : 12*r^2*s + (t*a-r*c) + h*(t*b+s*c) = 0)
    (h₂ : 12*r*s^2 + (s*c-t*b) + h*(t*a+r*c) = 0)
    (h₃ : 12*r*s*t + h*(s*a+r*b) = 0) :
    (system h r s t).det = 0 := by
  have hm : system h r s t *ᵥ ![a,b,c,12*r*s] = 0 := by
    ext i
    fin_cases i <;> simp [system, mulVec, dotProduct, Fin.sum_univ_four]
    · linarith
    · linarith
    · linarith
    · linarith
  by_contra hd
  have hi := mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have he := hi (hm.trans (mulVec_zero _).symm)
  have ha : a = 0 := congrFun he 0
  have hb : b = 0 := congrFun he 1
  have hc : c = 0 := congrFun he 2
  norm_num [ha,hb,hc] at hx

end TopComb.SphereTable
