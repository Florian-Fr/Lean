module

import TopComb.ConfigurationBundle.FourPointClasses
import TopComb.ConfigurationBundle.ProjectiveProducts

/-! # Axiom audit of the library: dual classes for four points and products of projective spaces

Prints the statements on the dual Stiefel–Whitney classes of the bundle over the space of four
unordered points, modulo the ideal of the elements that are not monomials, and on the pullback of
the bundle over the space of `2n` unordered points to a product of `n` real projective spaces.
Checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ConfigurationBundleExamples.lean`. -/

#check @TopComb.Configuration.reduction_totalSW_four
/--
info: 'TopComb.Configuration.reduction_totalSW_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.reduction_totalSW_four

#check @TopComb.Configuration.reduction_sw_four
/--
info: 'TopComb.Configuration.reduction_sw_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.reduction_sw_four

#check @TopComb.Configuration.reduction_dualTotal_four
/--
info: 'TopComb.Configuration.reduction_dualTotal_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.reduction_dualTotal_four

#check @TopComb.Configuration.reduction_dualTotal_four_three
/--
info: 'TopComb.Configuration.reduction_dualTotal_four_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.reduction_dualTotal_four_three

#check @TopComb.Configuration.reduction_dualTotal_four_six
/--
info: 'TopComb.Configuration.reduction_dualTotal_four_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.reduction_dualTotal_four_six

#check @TopComb.Configuration.reduction_dualSW_four_three
/--
info: 'TopComb.Configuration.reduction_dualSW_four_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.reduction_dualSW_four_three

#check @TopComb.Configuration.reduction_dualSW_four_six
/--
info: 'TopComb.Configuration.reduction_dualSW_four_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.reduction_dualSW_four_six

#check @TopComb.ProjectionBundle.HasRank.totalSW_piSum
/--
info: 'TopComb.ProjectionBundle.HasRank.totalSW_piSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_piSum

#check @TopComb.ProjectionBundle.dualSW_piSum_projective
/--
info: 'TopComb.ProjectionBundle.dualSW_piSum_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.dualSW_piSum_projective

#check @TopComb.ProjectionBundle.prod_factorClass_pow_ne_zero
/--
info: 'TopComb.ProjectionBundle.prod_factorClass_pow_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.prod_factorClass_pow_ne_zero

#check @TopComb.Configuration.exists_fiberMap_piSum
/--
info: 'TopComb.Configuration.exists_fiberMap_piSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.exists_fiberMap_piSum

#check @TopComb.Configuration.antipodalPairFiberMap
/--
info: 'TopComb.Configuration.antipodalPairFiberMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.antipodalPairFiberMap

#check @TopComb.Configuration.exists_projective_product
/--
info: 'TopComb.Configuration.exists_projective_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.exists_projective_product

#check @TopComb.Configuration.dualSW_configurationBundle_ne_zero_of_projective
/--
info: 'TopComb.Configuration.dualSW_configurationBundle_ne_zero_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_configurationBundle_ne_zero_of_projective
