module

import ConfigurationSpacesModTwo.Section4Dimensions

/-! # Audit of the dimensions in Section 4

The statements and the axioms of the theorems of `ConfigurationSpacesModTwo.Section4Dimensions`.
-/

namespace ConfigurationSpacesModTwo

#check @monomialBasis
/--
info: 'ConfigurationSpacesModTwo.monomialBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms monomialBasis

#check @corollary_4_15
/--
info: 'ConfigurationSpacesModTwo.corollary_4_15' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms corollary_4_15

#check @corollary_4_15_cohomology
/--
info: 'ConfigurationSpacesModTwo.corollary_4_15_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms corollary_4_15_cohomology

end ConfigurationSpacesModTwo
