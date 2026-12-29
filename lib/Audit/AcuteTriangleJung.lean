module

import TopComb.Convex.AcuteTriangleJung

/-! # Axiom audit: Jung's inequality in the plane from an acute triangle -/

#check TopComb.Jung.dist_eq_two_mul_mul_sin_angle
/--
info: 'TopComb.Jung.dist_eq_two_mul_mul_sin_angle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.dist_eq_two_mul_mul_sin_angle

#check TopComb.Jung.circumradius_le_of_acute_triangle
/--
info: 'TopComb.Jung.circumradius_le_of_acute_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.circumradius_le_of_acute_triangle

#check TopComb.Jung.exists_equilateral_of_circumradius_eq
/--
info: 'TopComb.Jung.exists_equilateral_of_circumradius_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_equilateral_of_circumradius_eq
