module

import TopComb.ClassifyingSpaces.SimplicialRealization.Universal

/-! Axiom audit for the geometric realization of simplicial spaces and the model `|G^{•+1}|` of the
universal principal `G`-space; see tom Dieck, *Transformation Groups*, I (8.22), Exercise 15. -/

#check @TopComb.SimplicialRealization.continuous_iff
/--
info: 'TopComb.SimplicialRealization.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.continuous_iff

#check @TopComb.SimplicialRealization.continuous_prod_iff
/--
info: 'TopComb.SimplicialRealization.continuous_prod_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.continuous_prod_iff

#check @TopComb.SimplicialRealization.map
/--
info: 'TopComb.SimplicialRealization.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.map

#check @TopComb.SimplicialRealization.continuousSMul_groupPowers
/--
info: 'TopComb.SimplicialRealization.continuousSMul_groupPowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.continuousSMul_groupPowers

#check @TopComb.SimplicialRealization.contractibleSpace_groupPowers
/--
info: 'TopComb.SimplicialRealization.contractibleSpace_groupPowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.contractibleSpace_groupPowers

#check @TopComb.SimplicialRealization.toMatrixFamily_smul
/--
info: 'TopComb.SimplicialRealization.toMatrixFamily_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.toMatrixFamily_smul

#check @TopComb.SimplicialRealization.continuous_toMatrixFamily
/--
info: 'TopComb.SimplicialRealization.continuous_toMatrixFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.continuous_toMatrixFamily

#check @TopComb.SimplicialRealization.isNumerablePrincipal_groupPowers
/--
info: 'TopComb.SimplicialRealization.isNumerablePrincipal_groupPowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.isNumerablePrincipal_groupPowers

#check @TopComb.SimplicialRealization.isUniversalPrincipal_groupPowers
/--
info: 'TopComb.SimplicialRealization.isUniversalPrincipal_groupPowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialRealization.isUniversalPrincipal_groupPowers
