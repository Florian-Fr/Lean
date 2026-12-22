module

import TopComb.Cohomology.BorelLocalization
import TopComb.Cohomology.BorelLocalizationCyclic

/-!
# Axiom audit for the localization theorem in Borel cohomology

`Cohomology/BorelLocalization.lean` and `Cohomology/BorelLocalizationCyclic.lean` (tom Dieck,
*Transformation Groups*, III.(3.3), (3.6), (4.2)). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.exists_singularCohomologyπ_eq_singularCup
/--
info: 'TopComb.exists_singularCohomologyπ_eq_singularCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singularCohomologyπ_eq_singularCup

#check TopComb.singularCup_eq_zero_of_union
/--
info: 'TopComb.singularCup_eq_zero_of_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCup_eq_zero_of_union

#check TopComb.singularCohomologyMap_subtypeVal_range_eq_zero
/--
info: 'TopComb.singularCohomologyMap_subtypeVal_range_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_subtypeVal_range_eq_zero

#check TopComb.exists_singularCohomologyMap_eq_of_inter
/--
info: 'TopComb.exists_singularCohomologyMap_eq_of_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singularCohomologyMap_eq_of_inter

#check TopComb.exists_singularCohomologyMap_eq_singularCup
/--
info: 'TopComb.exists_singularCohomologyMap_eq_singularCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singularCohomologyMap_eq_singularCup

#check TopComb.BorelClass.isMultiplicative_powers
/--
info: 'TopComb.BorelClass.isMultiplicative_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelClass.isMultiplicative_powers

#check TopComb.BorelClass.vanishesOn_mul
/--
info: 'TopComb.BorelClass.vanishesOn_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelClass.vanishesOn_mul

#check TopComb.exists_mem_forall_vanishesOn
/--
info: 'TopComb.exists_mem_forall_vanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_forall_vanishesOn

#check TopComb.cupProd_mem
/--
info: 'TopComb.cupProd_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cupProd_mem

#check TopComb.vanishesOn_cupProd
/--
info: 'TopComb.vanishesOn_cupProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishesOn_cupProd

#check TopComb.BorelClass.VanishesOn.of_equivariantMap
/--
info: 'TopComb.BorelClass.VanishesOn.of_equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelClass.VanishesOn.of_equivariantMap

#check TopComb.exists_mem_vanishesOn
/--
info: 'TopComb.exists_mem_vanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_vanishesOn

#check TopComb.exists_mem_borelCupAction_eq_zero
/--
info: 'TopComb.exists_mem_borelCupAction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_borelCupAction_eq_zero

#check TopComb.borel_restrict_range_eq_zero
/--
info: 'TopComb.borel_restrict_range_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borel_restrict_range_eq_zero

#check TopComb.borelLocalization
/--
info: 'TopComb.borelLocalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelLocalization

#check TopComb.isClosed_fixedSetSubMulAction
/--
info: 'TopComb.isClosed_fixedSetSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedSetSubMulAction

#check TopComb.isQuotientCoveringMap_discreteOrbit_bot
/--
info: 'TopComb.isQuotientCoveringMap_discreteOrbit_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientCoveringMap_discreteOrbit_bot

#check TopComb.mem_fixedPoints_discreteOrbit_top
/--
info: 'TopComb.mem_fixedPoints_discreteOrbit_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_discreteOrbit_top

#check TopComb.injective_cup_of_powers
/--
info: 'TopComb.injective_cup_of_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_cup_of_powers

#check TopComb.ne_zero_of_powers
/--
info: 'TopComb.ne_zero_of_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ne_zero_of_powers

#check TopComb.borelFamily_powers_zmod
/--
info: 'TopComb.borelFamily_powers_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelFamily_powers_zmod

#check TopComb.borelLocalization_fixedPoints_zmod
/--
info: 'TopComb.borelLocalization_fixedPoints_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelLocalization_fixedPoints_zmod
