module

import GHSpheres.CircleOddSpheres

/-! # Axiom audit: the Gromov–Hausdorff distance between the circle and odd spheres -/

#check GHSpheres.two_mul_ghDist_circle_odd_sphere
/--
info: 'GHSpheres.two_mul_ghDist_circle_odd_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.two_mul_ghDist_circle_odd_sphere
