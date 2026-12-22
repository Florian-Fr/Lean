module

import TopComb.Cohomology.BorelInduction

/-!
# Axiom audit for induction in Borel cohomology

`Cohomology/BorelInduction.lean` (tom Dieck, *Transformation Groups*, III.(1.9)). Every guarded
axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.isWeakHomotopyEquivalence_quotientProj
/--
info: 'TopComb.isWeakHomotopyEquivalence_quotientProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWeakHomotopyEquivalence_quotientProj

#check TopComb.balancedProductSwap
/--
info: 'TopComb.balancedProductSwap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductSwap

#check TopComb.bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence
/--
info: 'TopComb.bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence

#check TopComb.bijective_singularCohomologyMap_homeomorph
/--
info: 'TopComb.bijective_singularCohomologyMap_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularCohomologyMap_homeomorph

#check TopComb.bijective_singularCohomologyMap_comp
/--
info: 'TopComb.bijective_singularCohomologyMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularCohomologyMap_comp

#check TopComb.isQuotientCoveringMap_subgroup_universalGSpace
/--
info: 'TopComb.isQuotientCoveringMap_subgroup_universalGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientCoveringMap_subgroup_universalGSpace

#check TopComb.bijective_borelSubgroupModelMap
/--
info: 'TopComb.bijective_borelSubgroupModelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelSubgroupModelMap

#check TopComb.borelInductionHomeomorph
/--
info: 'TopComb.borelInductionHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelInductionHomeomorph

#check TopComb.borelInductionMap_eq
/--
info: 'TopComb.borelInductionMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelInductionMap_eq

#check TopComb.bijective_borelInduction
/--
info: 'TopComb.bijective_borelInduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelInduction

#check TopComb.borelInduction_borelCupAction
/--
info: 'TopComb.borelInduction_borelCupAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelInduction_borelCupAction
