module

import ConfigurationSpacesModTwo.Section7PrimesExample

/-! # Audit of Section 7

The statements and the axioms of the theorems of `ConfigurationSpacesModTwo.Section7PrimesExample`.
-/

namespace ConfigurationSpacesModTwo

#check @theorem_7_20_2_example_prime
/--
info: 'ConfigurationSpacesModTwo.theorem_7_20_2_example_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem_7_20_2_example_prime

#check @triangularPerms_sylow
/--
info: 'ConfigurationSpacesModTwo.triangularPerms_sylow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularPerms_sylow

#check @triangularBlockHom_apply
/--
info: 'ConfigurationSpacesModTwo.triangularBlockHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangularBlockHom_apply

end ConfigurationSpacesModTwo
