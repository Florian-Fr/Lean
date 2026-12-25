module

import TopComb.TransformationGroups.WeylDimension

/-! Axiom checks for the dimension of orbit spaces and orbit strata. -/

#check @TopComb.coveringDim_prod_of_locallyEuclidean
/--
info: 'TopComb.coveringDim_prod_of_locallyEuclidean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_prod_of_locallyEuclidean

#check @TopComb.coveringDim_eq_orbitRel_quotient_add_of_free
/--
info: 'TopComb.coveringDim_eq_orbitRel_quotient_add_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_eq_orbitRel_quotient_add_of_free

#check @TopComb.coveringDim_quotientPointsOfType_add_orbit_le
/--
info: 'TopComb.coveringDim_quotientPointsOfType_add_orbit_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotientPointsOfType_add_orbit_le

#check @TopComb.coveringDim_orbitRel_quotient_add_normalizerQuotient_le
/--
info: 'TopComb.coveringDim_orbitRel_quotient_add_normalizerQuotient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbitRel_quotient_add_normalizerQuotient_le

#check @TopComb.coveringDim_quotientPointsOfType_add_normalizerQuotient_le
/--
info: 'TopComb.coveringDim_quotientPointsOfType_add_normalizerQuotient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotientPointsOfType_add_normalizerQuotient_le

#check @TopComb.hasCoveringDimLE_quotientPointsOfType_of_fixed_le
/--
info: 'TopComb.hasCoveringDimLE_quotientPointsOfType_of_fixed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_quotientPointsOfType_of_fixed_le
