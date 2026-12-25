module

import ConfigurationSpacesModTwo.Basic

/-! # Audit of the notation

The statements and the axioms of the theorems of `ConfigurationSpacesModTwo.Basic`.
-/

namespace ConfigurationSpacesModTwo

#check @α_le
/--
info: 'ConfigurationSpacesModTwo.α_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms α_le

#check @one_le_α
/--
info: 'ConfigurationSpacesModTwo.one_le_α' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_α

#check @lt_two_pow_γ
/--
info: 'ConfigurationSpacesModTwo.lt_two_pow_γ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_two_pow_γ

#check @two_pow_γ_le
/--
info: 'ConfigurationSpacesModTwo.two_pow_γ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_pow_γ_le

#check @ε_le_α
/--
info: 'ConfigurationSpacesModTwo.ε_le_α' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ε_le_α

#check @mul_sub_ε_div_two
/--
info: 'ConfigurationSpacesModTwo.mul_sub_ε_div_two' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_sub_ε_div_two

#check @mul_sub_ε_div_two_int
/--
info: 'ConfigurationSpacesModTwo.mul_sub_ε_div_two_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_sub_ε_div_two_int

#check @cast_sub_α
/--
info: 'ConfigurationSpacesModTwo.cast_sub_α' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cast_sub_α

#check @cast_two_pow_γ_sub
/--
info: 'ConfigurationSpacesModTwo.cast_two_pow_γ_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cast_two_pow_γ_sub

end ConfigurationSpacesModTwo
