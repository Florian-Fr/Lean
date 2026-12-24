module

import TopComb.BorelCech.CircleProjectiveGenerators

/-! # Axiom audit of the library: circle actions on cohomology projective spaces

Prints the theorems of the modules `TopComb.BorelCech.CircleProjective*` on actions of the circle on
spaces of the cohomology type of a projective space (Bredon, *Introduction to Compact Transformation
Groups*, Propositions VII.5.3, VII.5.4 and VII.5.6, Theorem VII.5.5) and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CircleProjective.lean`. -/

#check TopComb.BorelCech.cohomologyRingMap_comp_eq
/--
info: 'TopComb.BorelCech.cohomologyRingMap_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyRingMap_comp_eq

#check TopComb.BorelCech.cohomologyRingMap_eq_self
/--
info: 'TopComb.BorelCech.cohomologyRingMap_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyRingMap_eq_self

#check TopComb.BorelCech.equivariantRingMap_comp
/--
info: 'TopComb.BorelCech.equivariantRingMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.equivariantRingMap_comp

#check TopComb.BorelCech.equivariantRingMap_id
/--
info: 'TopComb.BorelCech.equivariantRingMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.equivariantRingMap_id

#check TopComb.BorelCech.mapHom_vertexPoint
/--
info: 'TopComb.BorelCech.mapHom_vertexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapHom_vertexPoint

#check TopComb.BorelCech.fibreRestriction_equivariantRingMap
/--
info: 'TopComb.BorelCech.fibreRestriction_equivariantRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreRestriction_equivariantRingMap

#check TopComb.BorelCech.groupEquiv_cup
/--
info: 'TopComb.BorelCech.groupEquiv_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.groupEquiv_cup

#check TopComb.BorelCech.groupEquiv_one
/--
info: 'TopComb.BorelCech.groupEquiv_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.groupEquiv_one

#check TopComb.BorelCech.groupMap_groupEquiv
/--
info: 'TopComb.BorelCech.groupMap_groupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.groupMap_groupEquiv

#check TopComb.BorelCech.equivariantRingMap_of
/--
info: 'TopComb.BorelCech.equivariantRingMap_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.equivariantRingMap_of

#check TopComb.BorelCech.fibreRestriction_of
/--
info: 'TopComb.BorelCech.fibreRestriction_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreRestriction_of

#check TopComb.BorelCech.const_equivariant
/--
info: 'TopComb.BorelCech.const_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.const_equivariant

#check TopComb.BorelCech.circleElement_eq
/--
info: 'TopComb.BorelCech.circleElement_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleElement_eq

#check TopComb.BorelCech.equivariantRingMap_circleElement
/--
info: 'TopComb.BorelCech.equivariantRingMap_circleElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.equivariantRingMap_circleElement

#check TopComb.BorelCech.circleElement_mul_of
/--
info: 'TopComb.BorelCech.circleElement_mul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleElement_mul_of

#check TopComb.BorelCech.circleElement_mul_comm
/--
info: 'TopComb.BorelCech.circleElement_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleElement_mul_comm

#check TopComb.BorelCech.fibreRestriction_circleElement
/--
info: 'TopComb.BorelCech.fibreRestriction_circleElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreRestriction_circleElement

#check TopComb.BorelCech.exists_circleElement_mul
/--
info: 'TopComb.BorelCech.exists_circleElement_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_circleElement_mul

#check TopComb.BorelCech.aeval_circleElement_mul_comm
/--
info: 'TopComb.BorelCech.aeval_circleElement_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.aeval_circleElement_mul_comm

#check TopComb.BorelCech.exists_of_eq_pow
/--
info: 'TopComb.BorelCech.exists_of_eq_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_of_eq_pow

#check TopComb.BorelCech.exists_sum_aeval_mul_pow
/--
info: 'TopComb.BorelCech.exists_sum_aeval_mul_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_sum_aeval_mul_pow

#check TopComb.BorelCech.reduceRingHom_cohomologyRingMap
/--
info: 'TopComb.BorelCech.reduceRingHom_cohomologyRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.reduceRingHom_cohomologyRingMap

#check TopComb.BorelCech.comparisonRingHom_of
/--
info: 'TopComb.BorelCech.comparisonRingHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparisonRingHom_of

#check TopComb.BorelCech.comparisonRingHom_apply
/--
info: 'TopComb.BorelCech.comparisonRingHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparisonRingHom_apply

#check TopComb.BorelCech.bijective_comparisonRingHom
/--
info: 'TopComb.BorelCech.bijective_comparisonRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_comparisonRingHom

#check TopComb.BorelCech.fibreRestriction_comparisonRingHom
/--
info: 'TopComb.BorelCech.fibreRestriction_comparisonRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreRestriction_comparisonRingHom

#check TopComb.BorelCech.equivariantRingMap_comparisonRingHom
/--
info: 'TopComb.BorelCech.equivariantRingMap_comparisonRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.equivariantRingMap_comparisonRingHom

#check TopComb.BorelCech.comparisonRingHom_toBorelRing
/--
info: 'TopComb.BorelCech.comparisonRingHom_toBorelRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparisonRingHom_toBorelRing

#check TopComb.BorelCech.exists_toBorelRing_of
/--
info: 'TopComb.BorelCech.exists_toBorelRing_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_toBorelRing_of

#check TopComb.BorelCech.fibreRingMap_toBorelRing
/--
info: 'TopComb.BorelCech.fibreRingMap_toBorelRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreRingMap_toBorelRing

#check TopComb.BorelCech.toBorelRing_equivariantRingMap
/--
info: 'TopComb.BorelCech.toBorelRing_equivariantRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toBorelRing_equivariantRingMap

#check TopComb.BorelCech.exists_circleToBorel_of
/--
info: 'TopComb.BorelCech.exists_circleToBorel_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_circleToBorel_of

#check TopComb.BorelCech.fibreRingMap_circleToBorel
/--
info: 'TopComb.BorelCech.fibreRingMap_circleToBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreRingMap_circleToBorel

#check TopComb.BorelCech.circleToBorel_equivariantRingMap
/--
info: 'TopComb.BorelCech.circleToBorel_equivariantRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleToBorel_equivariantRingMap

#check TopComb.CechBorel.fromBase_eq_trivialPull
/--
info: 'TopComb.CechBorel.fromBase_eq_trivialPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase_eq_trivialPull

#check TopComb.CechBorel.trivialGroupMap_inv
/--
info: 'TopComb.CechBorel.trivialGroupMap_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupMap_inv

#check TopComb.CechBorel.borelGroupMap_trivialPull
/--
info: 'TopComb.CechBorel.borelGroupMap_trivialPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGroupMap_trivialPull

#check TopComb.CechBorel.borelGroupMap_fromBase
/--
info: 'TopComb.CechBorel.borelGroupMap_fromBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGroupMap_fromBase

#check TopComb.CechBorel.borelRingMap_baseRingMap
/--
info: 'TopComb.CechBorel.borelRingMap_baseRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMap_baseRingMap

#check TopComb.CechBorel.borelRingMap_borelRingMap
/--
info: 'TopComb.CechBorel.borelRingMap_borelRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMap_borelRingMap

#check TopComb.CechBorel.fixedAt_borelRingMap
/--
info: 'TopComb.CechBorel.fixedAt_borelRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedAt_borelRingMap

#check TopComb.CechBorel.fixedAt_eq_of_connectedSpace
/--
info: 'TopComb.CechBorel.fixedAt_eq_of_connectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedAt_eq_of_connectedSpace

#check TopComb.CechBorel.fixedAt_eq_of_isPreconnected
/--
info: 'TopComb.CechBorel.fixedAt_eq_of_isPreconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedAt_eq_of_isPreconnected

#check TopComb.CechBorel.pull_point_ne_zero
/--
info: 'TopComb.CechBorel.pull_point_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pull_point_ne_zero

#check TopComb.CechBorel.exists_smul_pull_point
/--
info: 'TopComb.CechBorel.exists_smul_pull_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_smul_pull_point

#check TopComb.CechBorel.exists_class_of_isClopen
/--
info: 'TopComb.CechBorel.exists_class_of_isClopen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_class_of_isClopen

#check TopComb.CechBorel.mem_of_fixedAt_eq
/--
info: 'TopComb.CechBorel.mem_of_fixedAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_of_fixedAt_eq

#check TopComb.BorelCech.of_eq_zero_of_odd
/--
info: 'TopComb.BorelCech.of_eq_zero_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.of_eq_zero_of_odd

#check TopComb.BorelCech.exists_equivariant_lift
/--
info: 'TopComb.BorelCech.exists_equivariant_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_equivariant_lift

#check TopComb.BorelCech.valueAt_eq_iff
/--
info: 'TopComb.BorelCech.valueAt_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_eq_iff

#check TopComb.BorelCech.circleRingEquiv_valueAt
/--
info: 'TopComb.BorelCech.circleRingEquiv_valueAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleRingEquiv_valueAt

#check TopComb.BorelCech.circleElement_point
/--
info: 'TopComb.BorelCech.circleElement_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleElement_point

#check TopComb.BorelCech.valueAt_circleElement
/--
info: 'TopComb.BorelCech.valueAt_circleElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_circleElement

#check TopComb.BorelCech.valueAt_aeval
/--
info: 'TopComb.BorelCech.valueAt_aeval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_aeval

#check TopComb.BorelCech.circleRingEquiv_monomial
/--
info: 'TopComb.BorelCech.circleRingEquiv_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleRingEquiv_monomial

#check TopComb.BorelCech.exists_monomial
/--
info: 'TopComb.BorelCech.exists_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_monomial

#check TopComb.BorelCech.valueAt_of
/--
info: 'TopComb.BorelCech.valueAt_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_of

#check TopComb.BorelCech.valueAt_equivariantRingMap
/--
info: 'TopComb.BorelCech.valueAt_equivariantRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_equivariantRingMap

#check TopComb.BorelCech.coeffAt_add_smul
/--
info: 'TopComb.BorelCech.coeffAt_add_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coeffAt_add_smul

#check TopComb.BorelCech.bijective_powers_two
/--
info: 'TopComb.BorelCech.bijective_powers_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_powers_two

#check TopComb.BorelCech.isIntCohomologySphere_onePoint_complex
/--
info: 'TopComb.BorelCech.isIntCohomologySphere_onePoint_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isIntCohomologySphere_onePoint_complex

#check TopComb.BorelCech.eq_of_fixed_onePoint
/--
info: 'TopComb.BorelCech.eq_of_fixed_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_of_fixed_onePoint

#check TopComb.BorelCech.smul_zero_onePoint
/--
info: 'TopComb.BorelCech.smul_zero_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.smul_zero_onePoint

#check TopComb.BorelCech.exists_fixedAt_ne
/--
info: 'TopComb.BorelCech.exists_fixedAt_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_fixedAt_ne

#check TopComb.BorelCech.fixedAt_circleToBorel
/--
info: 'TopComb.BorelCech.fixedAt_circleToBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedAt_circleToBorel

#check TopComb.BorelCech.circleToBorel_circleElement
/--
info: 'TopComb.BorelCech.circleToBorel_circleElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleToBorel_circleElement

#check TopComb.BorelCech.fixedAt_circleToBorel_of
/--
info: 'TopComb.BorelCech.fixedAt_circleToBorel_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedAt_circleToBorel_of

#check TopComb.BorelCech.circlePowHom_apply
/--
info: 'TopComb.BorelCech.circlePowHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circlePowHom_apply

#check TopComb.BorelCech.exists_powCoeff
/--
info: 'TopComb.BorelCech.exists_powCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_powCoeff

#check TopComb.BorelCech.pointMap_circleElement
/--
info: 'TopComb.BorelCech.pointMap_circleElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pointMap_circleElement

#check TopComb.BorelCech.powMap_circleElement
/--
info: 'TopComb.BorelCech.powMap_circleElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.powMap_circleElement

#check TopComb.BorelCech.valueAt_powMap
/--
info: 'TopComb.BorelCech.valueAt_powMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_powMap

#check TopComb.BorelCech.coeff_valueAt_powMap
/--
info: 'TopComb.BorelCech.coeff_valueAt_powMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coeff_valueAt_powMap

#check TopComb.BorelCech.circleRingEquiv_C_mul_X
/--
info: 'TopComb.BorelCech.circleRingEquiv_C_mul_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleRingEquiv_C_mul_X

#check TopComb.BorelCech.powCoeff_mul
/--
info: 'TopComb.BorelCech.powCoeff_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.powCoeff_mul

#check TopComb.BorelCech.pointMap_one_circleElement
/--
info: 'TopComb.BorelCech.pointMap_one_circleElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pointMap_one_circleElement

#check TopComb.BorelCech.dvd_powCoeff
/--
info: 'TopComb.BorelCech.dvd_powCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.dvd_powCoeff

#check TopComb.BorelCech.coeffAt_zero_eq
/--
info: 'TopComb.BorelCech.coeffAt_zero_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coeffAt_zero_eq

#check TopComb.BorelCech.spherePow_smul
/--
info: 'TopComb.BorelCech.spherePow_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.spherePow_smul

#check TopComb.BorelCech.spherePow_eq_iff
/--
info: 'TopComb.BorelCech.spherePow_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.spherePow_eq_iff

#check TopComb.BorelCech.surjective_spherePow
/--
info: 'TopComb.BorelCech.surjective_spherePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.surjective_spherePow

#check TopComb.BorelCech.smul_smul_swap
/--
info: 'TopComb.BorelCech.smul_smul_swap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.smul_smul_swap

#check TopComb.BorelCech.exists_spherePow_degree
/--
info: 'TopComb.BorelCech.exists_spherePow_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_spherePow_degree

#check TopComb.BorelCech.of_smul_eq
/--
info: 'TopComb.BorelCech.of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.of_smul_eq

#check TopComb.BorelCech.natAbs_powCoeff_prime
/--
info: 'TopComb.BorelCech.natAbs_powCoeff_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.natAbs_powCoeff_prime

#check TopComb.BorelCech.natAbs_powCoeff_pow
/--
info: 'TopComb.BorelCech.natAbs_powCoeff_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.natAbs_powCoeff_pow

#check TopComb.BorelCech.mem_connectedComponentIn_iff_dvd_of_reduce
/--
info: 'TopComb.BorelCech.mem_connectedComponentIn_iff_dvd_of_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_connectedComponentIn_iff_dvd_of_reduce

#check TopComb.BorelCech.mem_connectedComponentIn_iff_dvd
/--
info: 'TopComb.BorelCech.mem_connectedComponentIn_iff_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_connectedComponentIn_iff_dvd

#check TopComb.BorelCech.circleToBorel_circleElement_space
/--
info: 'TopComb.BorelCech.circleToBorel_circleElement_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleToBorel_circleElement_space

#check TopComb.BorelCech.borelRingMap_apply
/--
info: 'TopComb.BorelCech.borelRingMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.borelRingMap_apply

#check TopComb.BorelCech.eq_zero_of_fixedRingMap_eq_zero
/--
info: 'TopComb.BorelCech.eq_zero_of_fixedRingMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_zero_of_fixedRingMap_eq_zero

#check TopComb.BorelCech.fixedRingMap_circleToBorel_eq_zero
/--
info: 'TopComb.BorelCech.fixedRingMap_circleToBorel_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedRingMap_circleToBorel_eq_zero

#check TopComb.BorelCech.degreePart_pull_mul_aeval
/--
info: 'TopComb.BorelCech.degreePart_pull_mul_aeval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.degreePart_pull_mul_aeval

#check TopComb.BorelCech.eq_zero_of_fixedRingRestriction_eq_zero
/--
info: 'TopComb.BorelCech.eq_zero_of_fixedRingRestriction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_zero_of_fixedRingRestriction_eq_zero

#check TopComb.BorelCech.exists_fixedPoints_circleRoots_eq
/--
info: 'TopComb.BorelCech.exists_fixedPoints_circleRoots_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_fixedPoints_circleRoots_eq

#check TopComb.BorelCech.injective_fixedRingRestriction
/--
info: 'TopComb.BorelCech.injective_fixedRingRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_fixedRingRestriction

#check TopComb.BorelCech.groupMap_eq_zero_of_range_subset
/--
info: 'TopComb.BorelCech.groupMap_eq_zero_of_range_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.groupMap_eq_zero_of_range_subset

#check TopComb.BorelCech.groupMap_union_eq_zero
/--
info: 'TopComb.BorelCech.groupMap_union_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.groupMap_union_eq_zero

#check TopComb.BorelCech.eq_zero_of_groupMap_iUnion
/--
info: 'TopComb.BorelCech.eq_zero_of_groupMap_iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_zero_of_groupMap_iUnion

#check TopComb.BorelCech.eq_zero_of_restrict_subMulAction
/--
info: 'TopComb.BorelCech.eq_zero_of_restrict_subMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_zero_of_restrict_subMulAction

#check TopComb.BorelCech.fibreRestriction_trivialClass
/--
info: 'TopComb.BorelCech.fibreRestriction_trivialClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreRestriction_trivialClass

#check TopComb.BorelCech.valueAt_trivialClass
/--
info: 'TopComb.BorelCech.valueAt_trivialClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_trivialClass

#check TopComb.BorelCech.sub_aeval_valueAt_pow_eq_zero
/--
info: 'TopComb.BorelCech.sub_aeval_valueAt_pow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.sub_aeval_valueAt_pow_eq_zero

#check TopComb.BorelCech.evalTwo_C
/--
info: 'TopComb.BorelCech.evalTwo_C' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.evalTwo_C

#check TopComb.BorelCech.evalTwo_X
/--
info: 'TopComb.BorelCech.evalTwo_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.evalTwo_X

#check TopComb.BorelCech.evalTwo_eq_sum
/--
info: 'TopComb.BorelCech.evalTwo_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.evalTwo_eq_sum

#check TopComb.BorelCech.equivariantRingMap_evalTwo
/--
info: 'TopComb.BorelCech.equivariantRingMap_evalTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.equivariantRingMap_evalTwo

#check TopComb.BorelCech.fixedRingRestriction_evalTwo
/--
info: 'TopComb.BorelCech.fixedRingRestriction_evalTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedRingRestriction_evalTwo

#check TopComb.BorelCech.subRestriction_evalTwo
/--
info: 'TopComb.BorelCech.subRestriction_evalTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subRestriction_evalTwo

#check TopComb.BorelCech.valueAt_fixedRingRestriction
/--
info: 'TopComb.BorelCech.valueAt_fixedRingRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_fixedRingRestriction

#check TopComb.BorelCech.valueAt_subRestriction
/--
info: 'TopComb.BorelCech.valueAt_subRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.valueAt_subRestriction

#check TopComb.BorelCech.evalTwo_sub_pow_eq_zero
/--
info: 'TopComb.BorelCech.evalTwo_sub_pow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.evalTwo_sub_pow_eq_zero

#check TopComb.BorelCech.prod_sub_pow_eq_zero
/--
info: 'TopComb.BorelCech.prod_sub_pow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.prod_sub_pow_eq_zero

#check TopComb.BorelCech.exists_ringEquiv_quotient
/--
info: 'TopComb.BorelCech.exists_ringEquiv_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_ringEquiv_quotient

#check TopComb.BorelCech.exists_sub_one_dvd_smul_eq_zero
/--
info: 'TopComb.BorelCech.exists_sub_one_dvd_smul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_sub_one_dvd_smul_eq_zero

#check TopComb.BorelCech.smul_smul_eq_smul_sub
/--
info: 'TopComb.BorelCech.smul_smul_eq_smul_sub' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.smul_smul_eq_smul_sub

#check TopComb.BorelCech.injective_groupMap_fibreIncl_one
/--
info: 'TopComb.BorelCech.injective_groupMap_fibreIncl_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_groupMap_fibreIncl_one

#check TopComb.BorelCech.exists_lift_sub_one
/--
info: 'TopComb.BorelCech.exists_lift_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_lift_sub_one

#check TopComb.BorelCech.exists_coeffAt_eq_add
/--
info: 'TopComb.BorelCech.exists_coeffAt_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_coeffAt_eq_add

#check TopComb.BorelCech.bijective_powers_homeomorph
/--
info: 'TopComb.BorelCech.bijective_powers_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_powers_homeomorph

#check TopComb.BorelCech.rootsHomeomorph_mem_fixedPoints_iff
/--
info: 'TopComb.BorelCech.rootsHomeomorph_mem_fixedPoints_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rootsHomeomorph_mem_fixedPoints_iff

#check TopComb.BorelCech.mem_connectedComponentIn_rootsHomeomorph_iff
/--
info: 'TopComb.BorelCech.mem_connectedComponentIn_rootsHomeomorph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_connectedComponentIn_rootsHomeomorph_iff

#check TopComb.BorelCech.dvd_iff_of_mul_eq_powCoeff_mul
/--
info: 'TopComb.BorelCech.dvd_iff_of_mul_eq_powCoeff_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.dvd_iff_of_mul_eq_powCoeff_mul

#check TopComb.BorelCech.mem_connectedComponentIn_iff_dvd_mul
/--
info: 'TopComb.BorelCech.mem_connectedComponentIn_iff_dvd_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_connectedComponentIn_iff_dvd_mul

#check TopComb.BorelCech.subsingleton_odd_of_finrank_le
/--
info: 'TopComb.BorelCech.subsingleton_odd_of_finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subsingleton_odd_of_finrank_le

#check TopComb.BorelCech.isClosed_rootsFixed
/--
info: 'TopComb.BorelCech.isClosed_rootsFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isClosed_rootsFixed

#check TopComb.BorelCech.finite_range_stabilizer_subMulAction
/--
info: 'TopComb.BorelCech.finite_range_stabilizer_subMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.finite_range_stabilizer_subMulAction

#check TopComb.BorelCech.eulerChar_fixedPoints_circle_of_compactSpace
/--
info: 'TopComb.BorelCech.eulerChar_fixedPoints_circle_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerChar_fixedPoints_circle_of_compactSpace

#check TopComb.BorelCech.eulerChar_rootsFixed
/--
info: 'TopComb.BorelCech.eulerChar_rootsFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerChar_rootsFixed

#check TopComb.BorelCech.subsingleton_odd_fixedPoints_circleRoots
/--
info: 'TopComb.BorelCech.subsingleton_odd_fixedPoints_circleRoots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subsingleton_odd_fixedPoints_circleRoots

#check TopComb.BorelCech.coe_rootsComponent
/--
info: 'TopComb.BorelCech.coe_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coe_rootsComponent

#check TopComb.BorelCech.mem_rootsComponent_self
/--
info: 'TopComb.BorelCech.mem_rootsComponent_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_rootsComponent_self

#check TopComb.BorelCech.smul_rootsComponent
/--
info: 'TopComb.BorelCech.smul_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.smul_rootsComponent

#check TopComb.BorelCech.connectedSpace_rootsComponent
/--
info: 'TopComb.BorelCech.connectedSpace_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.connectedSpace_rootsComponent

#check TopComb.BorelCech.isClosed_rootsComponent
/--
info: 'TopComb.BorelCech.isClosed_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isClosed_rootsComponent

#check TopComb.BorelCech.compactSpace_rootsComponent
/--
info: 'TopComb.BorelCech.compactSpace_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.compactSpace_rootsComponent

#check TopComb.BorelCech.subsingleton_rootsComponent
/--
info: 'TopComb.BorelCech.subsingleton_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subsingleton_rootsComponent

#check TopComb.BorelCech.bijective_powers_smul
/--
info: 'TopComb.BorelCech.bijective_powers_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_powers_smul

#check TopComb.BorelCech.ne_zero_of_bijective_powers
/--
info: 'TopComb.BorelCech.ne_zero_of_bijective_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ne_zero_of_bijective_powers

#check TopComb.BorelCech.exists_bijective_powers_rootsComponent
/--
info: 'TopComb.BorelCech.exists_bijective_powers_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_bijective_powers_rootsComponent

#check TopComb.BorelCech.subRestriction_of
/--
info: 'TopComb.BorelCech.subRestriction_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subRestriction_of

#check TopComb.BorelCech.coeffAt_restrictClass
/--
info: 'TopComb.BorelCech.coeffAt_restrictClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coeffAt_restrictClass

#check TopComb.BorelCech.fibreRestriction_restrictClass
/--
info: 'TopComb.BorelCech.fibreRestriction_restrictClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreRestriction_restrictClass

#check TopComb.BorelCech.rootsComponent_mul_subset
/--
info: 'TopComb.BorelCech.rootsComponent_mul_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.rootsComponent_mul_subset

#check TopComb.BorelCech.mem_connectedComponentIn_rootsComponent_iff
/--
info: 'TopComb.BorelCech.mem_connectedComponentIn_rootsComponent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_connectedComponentIn_rootsComponent_iff

#check TopComb.BorelCech.cohomologyFG_rootsComponent
/--
info: 'TopComb.BorelCech.cohomologyFG_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyFG_rootsComponent

#check TopComb.BorelCech.exists_bijective_powers_rootsComponent_reduce
/--
info: 'TopComb.BorelCech.exists_bijective_powers_rootsComponent_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_bijective_powers_rootsComponent_reduce

#check TopComb.BorelCech.mem_rootsComponent_iff_dvd
/--
info: 'TopComb.BorelCech.mem_rootsComponent_iff_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_rootsComponent_iff_dvd

#check TopComb.BorelCech.isClosed_circleRoots
/--
info: 'TopComb.BorelCech.isClosed_circleRoots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isClosed_circleRoots

#check TopComb.BorelCech.isLocallySmooth_circleRoots
/--
info: 'TopComb.BorelCech.isLocallySmooth_circleRoots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isLocallySmooth_circleRoots

#check TopComb.BorelCech.isOpen_connectedComponent_rootsFixed
/--
info: 'TopComb.BorelCech.isOpen_connectedComponent_rootsFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isOpen_connectedComponent_rootsFixed

#check TopComb.BorelCech.cohomologyFG_rootsFixed
/--
info: 'TopComb.BorelCech.cohomologyFG_rootsFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyFG_rootsFixed

#check TopComb.BorelCech.eulerChar_biUnion
/--
info: 'TopComb.BorelCech.eulerChar_biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerChar_biUnion

#check TopComb.BorelCech.isOrientable_of_subsingleton_one
/--
info: 'TopComb.BorelCech.isOrientable_of_subsingleton_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isOrientable_of_subsingleton_one

#check TopComb.BorelCech.isOrientable_rootsComponent
/--
info: 'TopComb.BorelCech.isOrientable_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isOrientable_rootsComponent

#check TopComb.BorelCech.dim_eq_two_mul
/--
info: 'TopComb.BorelCech.dim_eq_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.dim_eq_two_mul

#check TopComb.BorelCech.eulerChar_projective
/--
info: 'TopComb.BorelCech.eulerChar_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eulerChar_projective

#check TopComb.BorelCech.dim_add_two_eq
/--
info: 'TopComb.BorelCech.dim_add_two_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.dim_add_two_eq

#check TopComb.BorelCech.nonempty_rootsCoordinates_homeomorph
/--
info: 'TopComb.BorelCech.nonempty_rootsCoordinates_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.nonempty_rootsCoordinates_homeomorph

#check TopComb.BorelCech.forall_circleRoots_zpow_eq_one_iff
/--
info: 'TopComb.BorelCech.forall_circleRoots_zpow_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.forall_circleRoots_zpow_eq_one_iff

#check TopComb.BorelCech.HasNormalRepresentation.exists_isLocallyEuclidean
/--
info: 'TopComb.BorelCech.HasNormalRepresentation.exists_isLocallyEuclidean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.HasNormalRepresentation.exists_isLocallyEuclidean

#check TopComb.BorelCech.prod_eq_prod_pow_of_card
/--
info: 'TopComb.BorelCech.prod_eq_prod_pow_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.prod_eq_prod_pow_of_card

#check TopComb.BorelCech.exists_forall_prime_dvd_iff
/--
info: 'TopComb.BorelCech.exists_forall_prime_dvd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_forall_prime_dvd_iff

#check TopComb.BorelCech.injective_coeff
/--
info: 'TopComb.BorelCech.injective_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_coeff

#check TopComb.BorelCech.card_filter_dvd_eq
/--
info: 'TopComb.BorelCech.card_filter_dvd_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.card_filter_dvd_eq

#check TopComb.BorelCech.natAbs_prod_eq
/--
info: 'TopComb.BorelCech.natAbs_prod_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.natAbs_prod_eq

#check TopComb.BorelCech.mem_fixedPoints_circleRoots_mul_iff
/--
info: 'TopComb.BorelCech.mem_fixedPoints_circleRoots_mul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_fixedPoints_circleRoots_mul_iff

#check TopComb.BorelCech.isLocallySmooth_rootsFixed
/--
info: 'TopComb.BorelCech.isLocallySmooth_rootsFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isLocallySmooth_rootsFixed

#check TopComb.BorelCech.isOrientable_int_rootsComponent
/--
info: 'TopComb.BorelCech.isOrientable_int_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isOrientable_int_rootsComponent

#check TopComb.BorelCech.exists_mem_rootsComponent_ne
/--
info: 'TopComb.BorelCech.exists_mem_rootsComponent_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_mem_rootsComponent_ne

#check TopComb.BorelCech.dvd_of_mem_rootsComponent
/--
info: 'TopComb.BorelCech.dvd_of_mem_rootsComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.dvd_of_mem_rootsComponent

#check TopComb.BorelCech.exists_weight_dvd
/--
info: 'TopComb.BorelCech.exists_weight_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_weight_dvd

#check TopComb.BorelCech.eq_one_of_forall_sq_eq_one
/--
info: 'TopComb.BorelCech.eq_one_of_forall_sq_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_one_of_forall_sq_eq_one

#check TopComb.BorelCech.exists_circle_weights
/--
info: 'TopComb.BorelCech.exists_circle_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_circle_weights

#check TopComb.BorelCech.exists_hasNormalRepresentation
/--
info: 'TopComb.BorelCech.exists_hasNormalRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_hasNormalRepresentation

#check TopComb.BorelCech.smul_eq_intCast_mul
/--
info: 'TopComb.BorelCech.smul_eq_intCast_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.smul_eq_intCast_mul

#check TopComb.BorelCech.bijective_powers_of_generator
/--
info: 'TopComb.BorelCech.bijective_powers_of_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_powers_of_generator

#check TopComb.BorelCech.exists_eq_intCast_mul_pow
/--
info: 'TopComb.BorelCech.exists_eq_intCast_mul_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_eq_intCast_mul_pow

#check TopComb.BorelCech.exists_lift_generator
/--
info: 'TopComb.BorelCech.exists_lift_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_lift_generator

#check TopComb.BorelCech.fixedPoints_subset_circleRoots
/--
info: 'TopComb.BorelCech.fixedPoints_subset_circleRoots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fixedPoints_subset_circleRoots

#check TopComb.BorelCech.exists_coeff
/--
info: 'TopComb.BorelCech.exists_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_coeff

#check TopComb.BorelCech.subset_connectedComponentIn_iff
/--
info: 'TopComb.BorelCech.subset_connectedComponentIn_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subset_connectedComponentIn_iff

#check TopComb.BorelCech.injective_fixedRingRestriction_of_projective
/--
info: 'TopComb.BorelCech.injective_fixedRingRestriction_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_fixedRingRestriction_of_projective

#check TopComb.BorelCech.exists_fixed_complex_projective_components
/--
info: 'TopComb.BorelCech.exists_fixed_complex_projective_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_fixed_complex_projective_components

#check TopComb.BorelCech.prod_weights_eq
/--
info: 'TopComb.BorelCech.prod_weights_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.prod_weights_eq

#check TopComb.BorelCech.exists_component_weight_dvd
/--
info: 'TopComb.BorelCech.exists_component_weight_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_component_weight_dvd
