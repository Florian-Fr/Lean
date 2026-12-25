module

import ConfigurationSpacesModTwo.Section2
import ConfigurationSpacesModTwo.Section3
import ConfigurationSpacesModTwo.Section6Bounds
import ConfigurationSpacesModTwo.Section7Detection
import ConfigurationSpacesModTwo.Section7Wreath

/-! # Audit of further statements

The statements and the axioms of listed theorems of several sections that the audits of the sections
do not contain.
-/

namespace ConfigurationSpacesModTwo

#check @definition_2_1_epicycles
/--
info: 'ConfigurationSpacesModTwo.definition_2_1_epicycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms definition_2_1_epicycles

#check @exists_mul_ne_zero_3_5_1
/--
info: 'ConfigurationSpacesModTwo.exists_mul_ne_zero_3_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_mul_ne_zero_3_5_1

#check @corollary_6_17_1
/--
info: 'ConfigurationSpacesModTwo.corollary_6_17_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms corollary_6_17_1

#check @corollary_7_17
/--
info: 'ConfigurationSpacesModTwo.corollary_7_17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms corollary_7_17

#check @restriction_sylow
/--
info: 'ConfigurationSpacesModTwo.restriction_sylow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms restriction_sylow

end ConfigurationSpacesModTwo
