module

public import TopComb.MetricThickening.Circle.CubicMax
public import ThickeningsOrbitopes.Defs
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Maxima of raked trigonometric polynomials of degree at most 3

A raked homogeneous trigonometric polynomial of degree at most `3` is
`cubicTrig A B C D t = A cos t + B sin t + C cos 3t + D sin 3t` (`rakedPoly_two_eq`,
`rakedPoly_one_eq`). This file determines where such a polynomial attains its maximum `M > 0`
when it attains it at two different points of the circle (`cubicTrig_max_pair`): the two points
are at distance at most `2π/3` on the circle, the polynomial attains `M` at no other point, except
when the distance is exactly `2π/3`, where it also attains `M` at the third vertex of the
equilateral triangle. For degree at most `1` (`C = D = 0`) the maximum is attained at only one
point of the circle.

The proof rotates the two points to `±a`. Since `±a` are maxima, the polynomial and its derivative
take equal values at `a` and `−a`, which forces `B = D = 0`; then the polynomial is a cubic in
`x = cos t`, and `M − p(t) = −4C (x − cos a)² (x + 2 cos a)`. Evaluating at `x = −1` gives
`cos a ≥ 1/2`.

The proofs are in the library module `TopComb.MetricThickening.Circle.CubicMax` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.cubicTrig, reducible]
alias cubicTrig := TopComb.CircleThickening.cubicTrig

@[inherit_doc TopComb.CircleThickening.hasDerivAt_cubicTrig]
alias hasDerivAt_cubicTrig := TopComb.CircleThickening.hasDerivAt_cubicTrig

@[inherit_doc TopComb.CircleThickening.cubicTrig_add_pi]
alias cubicTrig_add_pi := TopComb.CircleThickening.cubicTrig_add_pi

@[inherit_doc TopComb.CircleThickening.cubicTrig_congr]
alias cubicTrig_congr := TopComb.CircleThickening.cubicTrig_congr

@[inherit_doc TopComb.CircleThickening.cubicTrig_add]
alias cubicTrig_add := TopComb.CircleThickening.cubicTrig_add

@[inherit_doc TopComb.CircleThickening.cubicTrig_max_symm]
alias cubicTrig_max_symm := TopComb.CircleThickening.cubicTrig_max_symm

@[inherit_doc TopComb.CircleThickening.angle_coe_eq_add_of_sub_eq]
alias angle_coe_eq_add_of_sub_eq := TopComb.CircleThickening.angle_coe_eq_add_of_sub_eq

@[inherit_doc TopComb.CircleThickening.cubicTrig_max_pair]
alias cubicTrig_max_pair := TopComb.CircleThickening.cubicTrig_max_pair

end ThickeningsOrbitopes
