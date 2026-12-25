module

import ConfigurationSpacesModTwo.Section4Plane

/-! # Audit of Theorem 4.1 for `d = 2`

The statements and the axioms of the theorems of `ConfigurationSpacesModTwo.Section4Plane`.
-/

namespace ConfigurationSpacesModTwo

#check @theorem_4_1_plane_map
/--
info: 'ConfigurationSpacesModTwo.theorem_4_1_plane_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem_4_1_plane_map

#check @theorem_4_1_plane_step
/--
info: 'ConfigurationSpacesModTwo.theorem_4_1_plane_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem_4_1_plane_step

#check @theorem_4_1_plane_kernel
/--
info: 'ConfigurationSpacesModTwo.theorem_4_1_plane_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem_4_1_plane_kernel

#check @theorem_4_1_plane
/--
info: 'ConfigurationSpacesModTwo.theorem_4_1_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem_4_1_plane

end ConfigurationSpacesModTwo
