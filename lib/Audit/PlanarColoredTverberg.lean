module

import TopComb.PlanarColoredTverberg.Overview

/-! Audit of `TopComb.PlanarColoredTverberg`: rainbow triangles with a common point in the plane. -/

#check @TopComb.exists_rainbow_simplices_plane
/--
info: 'TopComb.exists_rainbow_simplices_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_simplices_plane

#check @TopComb.exists_rainbow_simplices_plane_finset
/--
info: 'TopComb.exists_rainbow_simplices_plane_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_simplices_plane_finset

#check @TopComb.PlanarColoredTverberg.exists_common_point
/--
info: 'TopComb.PlanarColoredTverberg.exists_common_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlanarColoredTverberg.exists_common_point

#check @TopComb.PlanarColoredTverberg.improves_three
/--
info: 'TopComb.PlanarColoredTverberg.improves_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlanarColoredTverberg.improves_three

#check @TopComb.PlanarColoredTverberg.improves_two
/--
info: 'TopComb.PlanarColoredTverberg.improves_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlanarColoredTverberg.improves_two
