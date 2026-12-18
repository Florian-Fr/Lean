module

import TopComb.TransformationGroups.UniversalBundle

/-! # Axiom audit of the library: universal `G`-spaces from associated bundles

Prints the statements that associated bundles `(G/H) ×_K P` have the extension property of
Theorem II.9.3 of Bredon's *Introduction to Compact Transformation Groups*, with the resulting
forms of Lemma II.9.4 and Theorem II.9.5, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/UniversalBundle.lean`. -/

#check TopComb.hasTypeExtensionProperty_balancedProduct
/-- info: 'TopComb.hasTypeExtensionProperty_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasTypeExtensionProperty_balancedProduct

#check TopComb.orbitTypeOf_balancedProduct
/-- info: 'TopComb.orbitTypeOf_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_balancedProduct

#check TopComb.compactSpace_balancedProduct
/-- info: 'TopComb.compactSpace_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_balancedProduct

#check TopComb.exists_closedCone_extension_balancedProduct
/-- info: 'TopComb.exists_closedCone_extension_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_closedCone_extension_balancedProduct

#check TopComb.isNUniversal_palaisJoin_balancedProduct
/-- info: 'TopComb.isNUniversal_palaisJoin_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNUniversal_palaisJoin_balancedProduct
