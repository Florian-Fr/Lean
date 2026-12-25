module

import ConfigurationSpacesModTwo.Section4Injectivity

/-! # Audit of Theorem 4.1

The statements and the axioms of the theorems of `ConfigurationSpacesModTwo.Section4Injectivity`.
-/

namespace ConfigurationSpacesModTwo

#check @theorem_4_1_map
/--
info: 'ConfigurationSpacesModTwo.theorem_4_1_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem_4_1_map

#check @theorem_4_1_kernel
/--
info: 'ConfigurationSpacesModTwo.theorem_4_1_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem_4_1_kernel

#check @theorem_4_1
/--
info: 'ConfigurationSpacesModTwo.theorem_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem_4_1

end ConfigurationSpacesModTwo
