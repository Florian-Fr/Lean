module

public import TopComb.SphereTable.Determinant
import Mathlib.Tactic.LinearCombination

/-!
# Four sign choices and the bound on the product of the vertical components

The height is scaled out of the cubic. Three signed sums of the four values give
the equations in Section 2 of hexagon:2610.00484v1. A quadratic inequality bounds the
squared norm in (2), without extracting a square root.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.RotationGroup

namespace TopComb.SphereTable

/-- Values of the cubic divided by the height, in the coordinates of a rotated frame.
The two varying coordinates `u,v` take values `±√3`. -/
def value (h a b c d e f r s t u v : ℝ) : ℝ :=
  let z := r*u+s*v+t
  2*z^3 - 6*z + (d*u+e*v+f) + h*(a*u+b*v+c)*z

/-- Vanishing of the three nonconstant Walsh coefficients, in the order of (2). -/
theorem coefficients {h a b c d e f r s t l w : ℝ} (hl : l^2 = 3)
    (hn : r^2+s^2+t^2 = 1)
    (hpp : value h a b c d e f r s t l l = w)
    (hpm : value h a b c d e f r s t l (-l) = w)
    (hmp : value h a b c d e f r s t (-l) l = w)
    (hmm : value h a b c d e f r s t (-l) (-l) = w) :
    12*r^2*s + e + h*(t*b+s*c) = 0 ∧
    12*r*s^2 + d + h*(t*a+r*c) = 0 ∧
    12*r*s*t + h*(s*a+r*b) = 0 := by
  have hl0 : l ≠ 0 := by intro he; rw [he] at hl; norm_num at hl
  unfold value at hpp hpm hmp hmm
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (show 4*l ≠ 0 by positivity)
    linear_combination hpp - hpm + hmp - hmm - 24*l*s*hn - 8*l*s*(3*r^2+s^2)*hl
  · apply mul_left_cancel₀ (show 4*l ≠ 0 by positivity)
    linear_combination hpp + hpm - hmp - hmm - 24*l*r*hn - 8*l*r*(r^2+3*s^2)*hl
  · apply mul_left_cancel₀ (show 4*l^2 ≠ 0 by positivity)
    linear_combination hpp - hpm - hmp + hmm

/-- Bound on the off-diagonal terms from the orthogonality of rows one and three. -/
theorem off_diag_le {r s t a b c : ℝ}
    (hx : a^2+b^2+c^2 = 1) (hn : r^2+s^2+t^2 = 1) (hz : r*a+s*b+t*c = 0) :
    (t*b+s*c)^2 + (t*a+r*c)^2 + (s*a+r*b)^2 ≤ 1 := by
  calc
    _ = (a^2+b^2+c^2)*(r^2+s^2+t^2) + (r*a+s*b+t*c)^2 -
        2*((r*a)^2 + (s*b)^2 + (t*c)^2) := by ring
    _ ≤ 1 := by rw [hx, hn, hz]; nlinarith [sq_nonneg (r*a), sq_nonneg (s*b), sq_nonneg (t*c)]

private theorem weighted_square (x y : ℝ) :
    (x+y)^2 ≤ 3/2*x^2 + 3*y^2 := by nlinarith [sq_nonneg (x-2*y)]

/-- Equation (2) implies `|rs| < 1/8`, in squared form. -/
theorem product_small {h a b c d e f r s t : ℝ} (hh : h^2 = 1/7)
    (hx : a^2+b^2+c^2 = 1) (hy : d^2+e^2+f^2 = 1)
    (hn : r^2+s^2+t^2 = 1) (hz : r*a+s*b+t*c = 0)
    (h₁ : 12*r^2*s + e + h*(t*b+s*c) = 0)
    (h₂ : 12*r*s^2 + d + h*(t*a+r*c) = 0)
    (h₃ : 12*r*s*t + h*(s*a+r*b) = 0) :
    (r*s)^2 < 1/64 := by
  have he : 144*(r*s)^2 = (e+h*(t*b+s*c))^2 + (d+h*(t*a+r*c))^2 +
      (h*(s*a+r*b))^2 := by
    rw [show e+h*(t*b+s*c) = -(12*r^2*s) by linarith,
      show d+h*(t*a+r*c) = -(12*r*s^2) by linarith,
      show h*(s*a+r*b) = -(12*r*s*t) by linarith]
    linear_combination -144*(r*s)^2*hn
  have hu : (h*(t*b+s*c))^2 + (h*(t*a+r*c))^2 + (h*(s*a+r*b))^2 ≤ 1/7 := by
    rw [mul_pow h, mul_pow h, mul_pow h, hh]
    linarith [off_diag_le hx hn hz]
  linarith [weighted_square e (h*(t*b+s*c)), weighted_square d (h*(t*a+r*c)),
    sq_nonneg (h*(s*a+r*b)), sq_nonneg f]

end TopComb.SphereTable
