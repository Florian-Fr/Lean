module

import TopComb.EquivariantHomotopy.CyclicSubgroupSums
import TopComb.EquivariantHomotopy.CyclotomicDegreeSums
import TopComb.EquivariantHomotopy.NormMap
import TopComb.EquivariantHomotopy.PointedCoinduction

/-! # Axiom audit of `EquivariantHomotopy/`

Prints the main results of `EquivariantHomotopy/` (tools for equivariant homotopy and degree
theory after T. tom Dieck, *Transformation Groups*, Sections II.4–II.6) and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/EquivariantHomotopy.lean`.
-/

#check @TopComb.normMap_comp_comp

/--
info: 'TopComb.normMap_comp_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normMap_comp_comp

#check @TopComb.normMap_surjective

/--
info: 'TopComb.normMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normMap_surjective

#check @TopComb.normMap_of_equivariant

/--
info: 'TopComb.normMap_of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normMap_of_equivariant

#check @TopComb.sum_eq_finsum_genSum

/--
info: 'TopComb.sum_eq_finsum_genSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_eq_finsum_genSum

#check @TopComb.sum_eq_sum_conjClasses_index_smul_genSum

/--
info: 'TopComb.sum_eq_sum_conjClasses_index_smul_genSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_eq_sum_conjClasses_index_smul_genSum

#check @TopComb.card_orbit_conjAct

/--
info: 'TopComb.card_orbit_conjAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_orbit_conjAct

#check @TopComb.genSum_eq_zero_of_not_isCyclic

/--
info: 'TopComb.genSum_eq_zero_of_not_isCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.genSum_eq_zero_of_not_isCyclic

#check @TopComb.degreeSum_eq_trace

/--
info: 'TopComb.degreeSum_eq_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeSum_eq_trace

#check @TopComb.exists_rat_degreeSum

/--
info: 'TopComb.exists_rat_degreeSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rat_degreeSum

#check @TopComb.exists_int_degreeSum

/--
info: 'TopComb.exists_int_degreeSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_int_degreeSum

#check @TopComb.isIntegral_lambdaRatio

/--
info: 'TopComb.isIntegral_lambdaRatio' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntegral_lambdaRatio

#check @TopComb.degreeSum_of_eq_one

/--
info: 'TopComb.degreeSum_of_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeSum_of_eq_one

#check @TopComb.exists_coinducedPointedHomotopyEquiv

/--
info: 'TopComb.exists_coinducedPointedHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coinducedPointedHomotopyEquiv
