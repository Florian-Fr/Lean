module

import TopComb.BorelFreeModules.LerayHirschBasis
import TopComb.ClassifyingSpaces.CyclicPeriodicity.Multiplication
import TopComb.ClassifyingSpaces.CyclicPeriodicity.PeriodicComplex
import TopComb.ClassifyingSpaces.CyclicPeriodicity.PowerRings
import TopComb.ClassifyingSpaces.CyclicPeriodicity.ProductMonomials
import TopComb.ClassifyingSpaces.CyclicPeriodicity.QuaternionicLine
import TopComb.ClassifyingSpaces.CyclicPeriodicity.QuaternionicRing
import TopComb.ClassifyingSpaces.CyclicPeriodicity.ScalarSpheres
import TopComb.ClassifyingSpaces.CyclicPeriodicity.SphereQuotients
import TopComb.ClassifyingSpaces.CyclicPeriodicity.SphereRestriction
import TopComb.ClassifyingSpaces.CyclicPeriodicity.UniversalModels
import TopComb.FiniteSkeletonModels.CellTransport
import TopComb.FiniteSkeletonModels.ContractibleComplex
import TopComb.FiniteSkeletonModels.SequentialUnion
import TopComb.LocalizationFamilies.CoefficientFamily
import TopComb.LocalizationFamilies.InvariantCoverings

/-!
# Axiom audit for cohomology of classifying spaces and localization families

`ClassifyingSpaces/CyclicPeriodicity`, `LocalizationFamilies`, `BorelFreeModules` and
`FiniteSkeletonModels` (tom Dieck, *Transformation Groups*, exercises III.(1.19), (2.7) and (3.15)).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `LerayHirschBasis` -/

/--
info: 'TopComb.bijective_familyLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_familyLerayHirsch

/--
info: 'TopComb.exists_basis_borelCohomologyRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_borelCohomologyRing

/--
info: 'TopComb.exists_basis_borelCohomologyRing_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_borelCohomologyRing_of_surjective

/--
info: 'TopComb.exists_basis_pullbackModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_pullbackModule

/--
info: 'TopComb.familyLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyLerayHirsch

/--
info: 'TopComb.familyLerayHirsch_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyLerayHirsch_apply

/--
info: 'TopComb.familyLerayHirsch_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyLerayHirsch_single

/--
info: 'TopComb.free_borelCohomologyRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.free_borelCohomologyRing

/--
info: 'TopComb.pullbackModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackModule

/-! ### `Multiplication` -/

/--
info: 'TopComb.JoinPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinPower

/--
info: 'TopComb.PowerCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerCircle

/--
info: 'TopComb.PowerCircle.one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerCircle.one

/--
info: 'TopComb.PowerCircle.smul_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerCircle.smul_def

/--
info: 'TopComb.PowerCircle.subsingleton_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerCircle.subsingleton_cohomology

/--
info: 'TopComb.PowerCircle.toCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerCircle.toCircle

/--
info: 'TopComb.bijective_cupRight_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cupRight_pull

/--
info: 'TopComb.bijective_cup_chern_of_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cup_chern_of_vanishing

/--
info: 'TopComb.bijective_cup_rootsClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cup_rootsClass

/--
info: 'TopComb.bijective_cup_rootsOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cup_rootsOrbit

/--
info: 'TopComb.bijective_pull_rootsPowerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_rootsPowerMap

/--
info: 'TopComb.bijective_rootsPowerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_rootsPowerMap

/--
info: 'TopComb.isOpenMap_rootsPowerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_rootsPowerMap

/--
info: 'TopComb.joinPowerFst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinPowerFst

/--
info: 'TopComb.joinPowerFst_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinPowerFst_smul

/--
info: 'TopComb.onOrbits_joinPowerFst_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onOrbits_joinPowerFst_comp

/--
info: 'TopComb.pull_cupRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_cupRight

/--
info: 'TopComb.pull_rootsPowerMap_chern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_rootsPowerMap_chern

/--
info: 'TopComb.rootsPowerHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootsPowerHomeomorph

/--
info: 'TopComb.rootsPowerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootsPowerMap

/--
info: 'TopComb.subsingleton_cohomology_joinPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_joinPower

/-! ### `PeriodicComplex` -/

/--
info: 'TopComb.cyclicDifference' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicDifference

/--
info: 'TopComb.cyclicDifference_apply' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicDifference_apply

/--
info: 'TopComb.cyclicNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicNorm

/--
info: 'TopComb.cyclicNorm_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicNorm_card

/--
info: 'TopComb.exact_periodicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_periodicComplex

/--
info: 'TopComb.nonempty_classifyingSpace_cohomology_cyclic_addEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_classifyingSpace_cohomology_cyclic_addEquiv

/--
info: 'TopComb.nonempty_classifyingSpace_cohomology_cyclic_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_classifyingSpace_cohomology_cyclic_even

/--
info: 'TopComb.nonempty_classifyingSpace_cohomology_cyclic_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_classifyingSpace_cohomology_cyclic_odd

/--
info: 'TopComb.nonempty_groupCohomology_cyclic_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_groupCohomology_cyclic_even

/--
info: 'TopComb.nonempty_groupCohomology_cyclic_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_groupCohomology_cyclic_odd

/-! ### `PowerRings` -/

/--
info: 'TopComb.CyclicCohomologyRing.alternatingClass_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.alternatingClass_ne_zero

/--
info: 'TopComb.CyclicCohomologyRing.classPow_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.classPow_ne_zero

/--
info: 'TopComb.CyclicCohomologyRing.exists_powerRingEquiv_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.exists_powerRingEquiv_odd

/--
info: 'TopComb.CyclicCohomologyRing.exists_powerRingEquiv_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.exists_powerRingEquiv_two

/--
info: 'TopComb.PolynomialTensorExterior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialTensorExterior

/--
info: 'TopComb.adjoin_generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.adjoin_generators

/--
info: 'TopComb.alternatingClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alternatingClass

/--
info: 'TopComb.alternatingPow' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alternatingPow

/--
info: 'TopComb.alternatingPow_mul_left' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alternatingPow_mul_left

/--
info: 'TopComb.alternatingPow_mul_right' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alternatingPow_mul_right

/--
info: 'TopComb.centralAeval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.centralAeval

/--
info: 'TopComb.centralAeval_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.centralAeval_X

/--
info: 'TopComb.centralAeval_commute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.centralAeval_commute

/--
info: 'TopComb.classPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classPow

/--
info: 'TopComb.cohomologyOf_alternatingClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyOf_alternatingClass

/--
info: 'TopComb.cohomologyOf_classPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyOf_classPow

/--
info: 'TopComb.cohomologyOf_one_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyOf_one_mul_comm

/--
info: 'TopComb.cohomologyOf_one_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyOf_one_mul_self

/--
info: 'TopComb.cohomologyOne_ne_zero_of_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyOne_ne_zero_of_ne_zero

/--
info: 'TopComb.exists_alternatingPow_mul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_alternatingPow_mul

/--
info: 'TopComb.exists_mvPolynomialEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mvPolynomialEquiv

/--
info: 'TopComb.exists_tensorExteriorEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tensorExteriorEquiv

/--
info: 'TopComb.exteriorGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorGenerator

/--
info: 'TopComb.exteriorGenerator_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorGenerator_mul_comm

/--
info: 'TopComb.exteriorGenerator_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorGenerator_mul_self

/--
info: 'TopComb.map_alternatingPow' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_alternatingPow

/--
info: 'TopComb.mul_cohomologyOf_one_of_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_cohomologyOf_one_of_two

/--
info: 'TopComb.mul_polynomialGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_polynomialGenerator

/--
info: 'TopComb.polynomialGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polynomialGenerator

/-! ### `ProductMonomials` -/

/--
info: 'TopComb.bijective_algebraMap_cohomologyRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_algebraMap_cohomologyRing

/--
info: 'TopComb.bijective_of_orderedMonomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_of_orderedMonomial

/--
info: 'TopComb.bijective_ringLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_ringLerayHirsch

/--
info: 'TopComb.exists_basis_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_power

/--
info: 'TopComb.exists_basis_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_prod

/--
info: 'TopComb.map_orderedMonomial' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_orderedMonomial

/--
info: 'TopComb.orderedMonomial' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedMonomial

/--
info: 'TopComb.orderedMonomial_zero' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedMonomial_zero

/--
info: 'TopComb.powerProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerProj

/--
info: 'TopComb.powerSplit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerSplit

/--
info: 'TopComb.ringLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ringLerayHirsch

/--
info: 'TopComb.ringLerayHirsch_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ringLerayHirsch_apply

/--
info: 'TopComb.ringLerayHirsch_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ringLerayHirsch_single

/--
info: 'TopComb.singularCup_rightUnitor_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCup_rightUnitor_eq

/--
info: 'TopComb.span_orderedMonomial_mul_mem' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.span_orderedMonomial_mul_mem

/-! ### `QuaternionicLine` -/

/--
info: 'TopComb.QuaternionNumeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration

/--
info: 'TopComb.QuaternionNumeration.IsEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.IsEulerClass

/--
info: 'TopComb.QuaternionNumeration.IsEulerClass.exists_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.IsEulerClass.exists_gysin

/--
info: 'TopComb.QuaternionNumeration.balancedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.balancedHomeomorph

/--
info: 'TopComb.QuaternionNumeration.balancedHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.balancedHomeomorph_mk

/--
info: 'TopComb.QuaternionNumeration.base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.base

/--
info: 'TopComb.QuaternionNumeration.c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.c

/--
info: 'TopComb.QuaternionNumeration.c_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.c_of_pos

/--
info: 'TopComb.QuaternionNumeration.c_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.c_smul

/--
info: 'TopComb.QuaternionNumeration.change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.change

/--
info: 'TopComb.QuaternionNumeration.change_mul_change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.change_mul_change

/--
info: 'TopComb.QuaternionNumeration.change_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.change_proj

/--
info: 'TopComb.QuaternionNumeration.change_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.change_self

/--
info: 'TopComb.QuaternionNumeration.continuousOn_c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.continuousOn_c

/--
info: 'TopComb.QuaternionNumeration.continuousOn_change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.continuousOn_change

/--
info: 'TopComb.QuaternionNumeration.continuousOn_localSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.continuousOn_localSection

/--
info: 'TopComb.QuaternionNumeration.continuous_ofSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.continuous_ofSphere

/--
info: 'TopComb.QuaternionNumeration.continuous_toBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.continuous_toBalanced

/--
info: 'TopComb.QuaternionNumeration.continuous_toLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.continuous_toLine

/--
info: 'TopComb.QuaternionNumeration.coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.coord

/--
info: 'TopComb.QuaternionNumeration.coord_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.coord_smul

/--
info: 'TopComb.QuaternionNumeration.exists_isEulerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.exists_isEulerClass

/--
info: 'TopComb.QuaternionNumeration.exists_mem_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.exists_mem_base

/--
info: 'TopComb.QuaternionNumeration.exists_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.exists_pos

/--
info: 'TopComb.QuaternionNumeration.isCountablyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.isCountablyNumerable

/--
info: 'TopComb.QuaternionNumeration.isOpen_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.isOpen_base

/--
info: 'TopComb.QuaternionNumeration.line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.line

/--
info: 'TopComb.QuaternionNumeration.localSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.localSection

/--
info: 'TopComb.QuaternionNumeration.localSection_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.localSection_proj

/--
info: 'TopComb.QuaternionNumeration.localTriv_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.localTriv_eq

/--
info: 'TopComb.QuaternionNumeration.localTriv_toLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.localTriv_toLine

/--
info: 'TopComb.QuaternionNumeration.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.nonempty

/--
info: 'TopComb.QuaternionNumeration.norm_localTriv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.norm_localTriv

/--
info: 'TopComb.QuaternionNumeration.normedSpaceReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.normedSpaceReal

/--
info: 'TopComb.QuaternionNumeration.ofSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.ofSphere

/--
info: 'TopComb.QuaternionNumeration.ofSphere_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.ofSphere_eq

/--
info: 'TopComb.QuaternionNumeration.partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.partition

/--
info: 'TopComb.QuaternionNumeration.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.proj

/--
info: 'TopComb.QuaternionNumeration.rho' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.rho

/--
info: 'TopComb.QuaternionNumeration.rho_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.rho_smul

/--
info: 'TopComb.QuaternionNumeration.sphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.sphereHomeomorph

/--
info: 'TopComb.QuaternionNumeration.toBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.toBalanced

/--
info: 'TopComb.QuaternionNumeration.toBalanced_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.toBalanced_eq

/--
info: 'TopComb.QuaternionNumeration.toLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.toLine

/--
info: 'TopComb.QuaternionNumeration.toLine_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.toLine_smul

/--
info: 'TopComb.QuaternionNumeration.toSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.toSphere

/--
info: 'TopComb.QuaternionNumeration.vectorBundleReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.vectorBundleReal

/--
info: 'TopComb.QuaternionNumeration.weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionNumeration.weight

/--
info: 'TopComb.RightQuaternion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion

/--
info: 'TopComb.RightQuaternion.continuous_leftMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.continuous_leftMul

/--
info: 'TopComb.RightQuaternion.finrank_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.finrank_real

/--
info: 'TopComb.RightQuaternion.leftMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.leftMul

/--
info: 'TopComb.RightQuaternion.leftMul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.leftMul_apply

/--
info: 'TopComb.RightQuaternion.norm_coeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.norm_coeComplex

/--
info: 'TopComb.RightQuaternion.norm_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.norm_unit

/--
info: 'TopComb.RightQuaternion.norm_unit_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.norm_unit_smul

/--
info: 'TopComb.RightQuaternion.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.of

/--
info: 'TopComb.RightQuaternion.smul_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.smul_def

/--
info: 'TopComb.RightQuaternion.unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.unit

/--
info: 'TopComb.RightQuaternion.unit_smul_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.unit_smul_def

/--
info: 'TopComb.RightQuaternion.val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RightQuaternion.val

/--
info: 'TopComb.UnitQuaternion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitQuaternion

/-! ### `QuaternionicRing` -/

/--
info: 'TopComb.bijective_aeval_of_periodic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_aeval_of_periodic

/--
info: 'TopComb.bijective_aeval_quaternionEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_aeval_quaternionEuler

/--
info: 'TopComb.bijective_cup_quaternionEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cup_quaternionEuler

/--
info: 'TopComb.bijective_smul_degreePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_smul_degreePow

/--
info: 'TopComb.cohomologyOf_degreePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyOf_degreePow

/--
info: 'TopComb.degreePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePow

/--
info: 'TopComb.isEulerClass_quaternionEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEulerClass_quaternionEuler

/--
info: 'TopComb.quaternionEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quaternionEuler

/--
info: 'TopComb.quaternionNumeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quaternionNumeration

/--
info: 'TopComb.quaternionRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quaternionRingEquiv

/--
info: 'TopComb.quaternionRingEquiv_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quaternionRingEquiv_X

/--
info: 'TopComb.subsingleton_cohomology_quaternion_low' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_quaternion_low

/-! ### `ScalarSpheres` -/

/--
info: 'TopComb.InfiniteScalarSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere

/--
info: 'TopComb.InfiniteScalarSphere.basePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.basePoint

/--
info: 'TopComb.InfiniteScalarSphere.coe_scalarPhase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coe_scalarPhase

/--
info: 'TopComb.InfiniteScalarSphere.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.continuous_iff

/--
info: 'TopComb.InfiniteScalarSphere.continuous_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.continuous_incl

/--
info: 'TopComb.InfiniteScalarSphere.continuous_ofSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.continuous_ofSeq

/--
info: 'TopComb.InfiniteScalarSphere.continuous_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.continuous_prod

/--
info: 'TopComb.InfiniteScalarSphere.continuous_shiftSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.continuous_shiftSeq

/--
info: 'TopComb.InfiniteScalarSphere.continuous_toJoinFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.continuous_toJoinFun

/--
info: 'TopComb.InfiniteScalarSphere.contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.contractibleSpace

/--
info: 'TopComb.InfiniteScalarSphere.coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord

/--
info: 'TopComb.InfiniteScalarSphere.coord_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord_incl

/--
info: 'TopComb.InfiniteScalarSphere.coord_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord_ne_zero

/--
info: 'TopComb.InfiniteScalarSphere.coord_ofSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord_ofSeq

/--
info: 'TopComb.InfiniteScalarSphere.coord_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord_smul

/--
info: 'TopComb.InfiniteScalarSphere.exists_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.exists_incl

/--
info: 'TopComb.InfiniteScalarSphere.exists_incl_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.exists_incl_eq

/--
info: 'TopComb.InfiniteScalarSphere.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.ext

/--
info: 'TopComb.InfiniteScalarSphere.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.incl

/--
info: 'TopComb.InfiniteScalarSphere.incl_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.incl_injective

/--
info: 'TopComb.InfiniteScalarSphere.incl_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.incl_smul

/--
info: 'TopComb.InfiniteScalarSphere.ofSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.ofSeq

/--
info: 'TopComb.InfiniteScalarSphere.ofSeq_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.ofSeq_congr

/--
info: 'TopComb.InfiniteScalarSphere.ofSeq_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.ofSeq_coord

/--
info: 'TopComb.InfiniteScalarSphere.pointHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.pointHomotopy

/--
info: 'TopComb.InfiniteScalarSphere.pointHomotopy_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.pointHomotopy_one

/--
info: 'TopComb.InfiniteScalarSphere.pointHomotopy_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.pointHomotopy_zero

/--
info: 'TopComb.InfiniteScalarSphere.range_incl_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.range_incl_mono

/--
info: 'TopComb.InfiniteScalarSphere.scalarPhase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.scalarPhase

/--
info: 'TopComb.InfiniteScalarSphere.segPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.segPoint

/--
info: 'TopComb.InfiniteScalarSphere.segPoint_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.segPoint_bound

/--
info: 'TopComb.InfiniteScalarSphere.segPoint_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.segPoint_ne_zero

/--
info: 'TopComb.InfiniteScalarSphere.segShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.segShift

/--
info: 'TopComb.InfiniteScalarSphere.segShift_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.segShift_bound

/--
info: 'TopComb.InfiniteScalarSphere.segShift_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.segShift_ne_zero

/--
info: 'TopComb.InfiniteScalarSphere.shiftHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.shiftHomotopy

/--
info: 'TopComb.InfiniteScalarSphere.shiftHomotopy_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.shiftHomotopy_zero

/--
info: 'TopComb.InfiniteScalarSphere.shiftSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.shiftSeq

/--
info: 'TopComb.InfiniteScalarSphere.support_finite_of_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.support_finite_of_bound

/--
info: 'TopComb.InfiniteScalarSphere.support_segPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.support_segPoint

/--
info: 'TopComb.InfiniteScalarSphere.support_segShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.support_segShift

/--
info: 'TopComb.InfiniteScalarSphere.toJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.toJoin

/--
info: 'TopComb.InfiniteScalarSphere.toJoinFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.toJoinFun

/--
info: 'TopComb.InfiniteScalarSphere.toJoin_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.toJoin_smul

/--
info: 'TopComb.ScalarSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere

/--
info: 'TopComb.ScalarSphere.continuous_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.continuous_coord

/--
info: 'TopComb.ScalarSphere.continuous_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.continuous_vec

/--
info: 'TopComb.ScalarSphere.coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.coord

/--
info: 'TopComb.ScalarSphere.coord_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.coord_of_le

/--
info: 'TopComb.ScalarSphere.coord_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.coord_of_lt

/--
info: 'TopComb.ScalarSphere.coord_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.coord_smul

/--
info: 'TopComb.ScalarSphere.hasSum_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.hasSum_coord

/--
info: 'TopComb.ScalarSphere.norm_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.norm_vec

/--
info: 'TopComb.ScalarSphere.ofVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.ofVec

/--
info: 'TopComb.ScalarSphere.toJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.toJoin

/--
info: 'TopComb.ScalarSphere.toJoin_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.toJoin_smul

/--
info: 'TopComb.ScalarSphere.vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.vec

/--
info: 'TopComb.ScalarSphere.vec_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.vec_injective

/--
info: 'TopComb.ScalarSphere.vec_ofVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.vec_ofVec

/--
info: 'TopComb.ScalarSphere.vec_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.vec_smul

/-! ### `SphereQuotients` -/

/--
info: 'TopComb.ScalarSphere.bijective_cup_orbitChern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.bijective_cup_orbitChern

/--
info: 'TopComb.ScalarSphere.cohomologyOrbitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.cohomologyOrbitEquiv

/--
info: 'TopComb.ScalarSphere.exists_gysin_scalarSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.exists_gysin_scalarSphere

/--
info: 'TopComb.ScalarSphere.homeomorphRealSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.homeomorphRealSphere

/--
info: 'TopComb.ScalarSphere.homeomorphSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.homeomorphSphere

/--
info: 'TopComb.ScalarSphere.injective_gysin_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.injective_gysin_of_odd

/--
info: 'TopComb.ScalarSphere.nonempty_cohomology_rootsOrbit_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.nonempty_cohomology_rootsOrbit_even

/--
info: 'TopComb.ScalarSphere.nonempty_cohomology_rootsOrbit_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.nonempty_cohomology_rootsOrbit_odd

/--
info: 'TopComb.ScalarSphere.nonempty_cohomology_rootsOrbit_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.nonempty_cohomology_rootsOrbit_top

/--
info: 'TopComb.ScalarSphere.nonempty_cohomology_rootsOrbit_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.nonempty_cohomology_rootsOrbit_zero

/--
info: 'TopComb.ScalarSphere.numeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.numeration

/--
info: 'TopComb.ScalarSphere.orbitChern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.orbitChern

/--
info: 'TopComb.ScalarSphere.orbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.orbitHomeomorph

/--
info: 'TopComb.ScalarSphere.subsingleton_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.subsingleton_cohomology

/--
info: 'TopComb.ScalarSphere.subsingleton_cohomology_orbit_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.subsingleton_cohomology_orbit_of_lt

/--
info: 'TopComb.ScalarSphere.subsingleton_cohomology_orbit_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.subsingleton_cohomology_orbit_of_odd

/--
info: 'TopComb.ScalarSphere.subsingleton_cohomology_rootsOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ScalarSphere.subsingleton_cohomology_rootsOrbit

/--
info: 'TopComb.nonempty_equiv_quotSMulTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equiv_quotSMulTop

/--
info: 'TopComb.nonempty_equiv_torsionBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equiv_torsionBy

/-! ### `SphereRestriction` -/

/--
info: 'TopComb.FreeCircleProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeCircleProduct

/--
info: 'TopComb.bijective_pull_joinPower_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_joinPower_snd

/--
info: 'TopComb.bijective_pull_rootsPowerMap_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pull_rootsPowerMap_sphere

/--
info: 'TopComb.finrank_cohomology_sphereRoots_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_cohomology_sphereRoots_odd

/--
info: 'TopComb.freeCircleProductJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeCircleProductJoin

/--
info: 'TopComb.freeCircleProductOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeCircleProductOrbit

/--
info: 'TopComb.injective_cup_sphereRoots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_cup_sphereRoots

/--
info: 'TopComb.injective_pull_of_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_pull_of_section

/--
info: 'TopComb.injective_pull_sphereRootsMap_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_pull_sphereRootsMap_odd

/--
info: 'TopComb.injective_pull_sphereRootsMap_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_pull_sphereRootsMap_one

/--
info: 'TopComb.nontrivial_cohomology_rootsOrbit_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nontrivial_cohomology_rootsOrbit_odd

/--
info: 'TopComb.pull_ofHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_ofHom_comp

/--
info: 'TopComb.pull_ofHom_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_ofHom_id

/--
info: 'TopComb.pull_rootsPowerMap_sphereChern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_rootsPowerMap_sphereChern

/--
info: 'TopComb.rootsOrbitChern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootsOrbitChern

/--
info: 'TopComb.rootsOrbitProj_comp_sphereRootsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootsOrbitProj_comp_sphereRootsMap

/--
info: 'TopComb.rootsPowerMap_comp_sphereRootsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootsPowerMap_comp_sphereRootsMap

/--
info: 'TopComb.sphereCircleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCircleMap

/--
info: 'TopComb.spherePowerJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePowerJoin

/--
info: 'TopComb.spherePowerJoin_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePowerJoin_smul

/--
info: 'TopComb.spherePowerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePowerMap

/--
info: 'TopComb.spherePowerMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePowerMap_smul

/--
info: 'TopComb.sphereRootsIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereRootsIncl

/--
info: 'TopComb.sphereRootsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereRootsMap

/--
info: 'TopComb.subsingleton_cohomology_prod_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_prod_circle

/--
info: 'TopComb.subsingleton_cohomology_spherePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_spherePower

/--
info: 'TopComb.surjective_pull_sphereCircleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pull_sphereCircleMap

/--
info: 'TopComb.surjective_pull_sphereRootsIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pull_sphereRootsIncl

/--
info: 'TopComb.surjective_pull_sphereRootsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pull_sphereRootsMap

/--
info: 'TopComb.surjective_pull_sphereRootsMap_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pull_sphereRootsMap_even

/--
info: 'TopComb.surjective_pull_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_pull_zero

/-! ### `UniversalModels` -/

/--
info: 'TopComb.InfiniteScalarSphere.exists_equiv_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.exists_equiv_join

/--
info: 'TopComb.InfiniteScalarSphere.isNumerablePrincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.isNumerablePrincipal

/--
info: 'TopComb.InfiniteScalarSphere.isNumerablePrincipal_circleRoots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.isNumerablePrincipal_circleRoots

/--
info: 'TopComb.MilnorJoin.IsEquivariantHomotopyEquiv.exists_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.IsEquivariantHomotopyEquiv.exists_symm

/--
info: 'TopComb.MilnorJoin.IsEquivariantHomotopyEquiv.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.IsEquivariantHomotopyEquiv.trans

/--
info: 'TopComb.MilnorJoin.exists_isEquivariantHomotopyEquiv_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.exists_isEquivariantHomotopyEquiv_of_contractible

/--
info: 'TopComb.MilnorJoin.homotopicWith_postcomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.homotopicWith_postcomp

/--
info: 'TopComb.MilnorJoin.homotopicWith_precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.homotopicWith_precomp

/-! ### `CellTransport` -/

/--
info: 'TopComb.GCellAttachment.eq_one_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.eq_one_of_smul_eq

/--
info: 'TopComb.GCellAttachment.finite_index_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.finite_index_of_isCompact

/--
info: 'TopComb.GCellAttachment.mapEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.mapEmbedding

/--
info: 'TopComb.GCellAttachment.underlying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.underlying

/-! ### `ContractibleComplex` -/

/--
info: 'TopComb.ActionSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ActionSpace

/--
info: 'TopComb.ActionSpace.act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ActionSpace.act

/--
info: 'TopComb.ActionSpace.carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ActionSpace.carrier

/--
info: 'TopComb.ActionSpace.cts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ActionSpace.cts

/--
info: 'TopComb.ActionSpace.top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ActionSpace.top

/--
info: 'TopComb.ConeStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep

/--
info: 'TopComb.ConeStep.base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.base

/--
info: 'TopComb.ConeStep.cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.cells

/--
info: 'TopComb.ConeStep.chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.chain

/--
info: 'TopComb.ConeStep.chain_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.chain_base

/--
info: 'TopComb.ConeStep.chain_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.chain_homotopy

/--
info: 'TopComb.ConeStep.compactSpace_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.compactSpace_chain

/--
info: 'TopComb.ConeStep.emptySpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.emptySpace

/--
info: 'TopComb.ConeStep.exists_attachingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.exists_attachingMap

/--
info: 'TopComb.ConeStep.exists_first' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.exists_first

/--
info: 'TopComb.ConeStep.exists_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.exists_next

/--
info: 'TopComb.ConeStep.finite_cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.finite_cells

/--
info: 'TopComb.ConeStep.free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.free

/--
info: 'TopComb.ConeStep.free_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.free_chain

/--
info: 'TopComb.ConeStep.homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.homotopy

/--
info: 'TopComb.ConeStep.homotopy_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.homotopy_one

/--
info: 'TopComb.ConeStep.homotopy_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.homotopy_zero

/--
info: 'TopComb.ConeStep.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.incl

/--
info: 'TopComb.ConeStep.incl_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.incl_smul

/--
info: 'TopComb.ConeStep.isClosedEmbedding_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.isClosedEmbedding_incl

/--
info: 'TopComb.ConeStep.isotropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.isotropy_eq

/--
info: 'TopComb.ConeStep.space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeStep.space

/--
info: 'TopComb.exists_contractible_free_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contractible_free_complex

/-! ### `SequentialUnion` -/

/--
info: 'TopComb.SequentialUnion' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion

/--
info: 'TopComb.SequentialUnion.apply_push' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.apply_push

/--
info: 'TopComb.SequentialUnion.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.continuousSMul

/--
info: 'TopComb.SequentialUnion.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.continuous_iff

/--
info: 'TopComb.SequentialUnion.continuous_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.continuous_of

/--
info: 'TopComb.SequentialUnion.exists_of_eq' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.exists_of_eq

/--
info: 'TopComb.SequentialUnion.isClosedEmbedding_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.isClosedEmbedding_of

/--
info: 'TopComb.SequentialUnion.isClosedEmbedding_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.isClosedEmbedding_push

/--
info: 'TopComb.SequentialUnion.isClosed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.isClosed_iff

/--
info: 'TopComb.SequentialUnion.lift' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.lift

/--
info: 'TopComb.SequentialUnion.lift_of' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.lift_of

/--
info: 'TopComb.SequentialUnion.mulAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.mulAction

/--
info: 'TopComb.SequentialUnion.of' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.of

/--
info: 'TopComb.SequentialUnion.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.of_injective

/--
info: 'TopComb.SequentialUnion.of_push' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.of_push

/--
info: 'TopComb.SequentialUnion.of_succ' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.of_succ

/--
info: 'TopComb.sequencePush' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sequencePush

/--
info: 'TopComb.sequencePush_self' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sequencePush_self

/--
info: 'TopComb.sequencePush_succ' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sequencePush_succ

/--
info: 'TopComb.sequencePush_trans' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sequencePush_trans

/--
info: 'TopComb.sequentialSetoid' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sequentialSetoid

/-! ### `CoefficientFamily` -/

/--
info: 'TopComb.BorelClass.VanishesOn.borelCupAction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelClass.VanishesOn.borelCupAction_eq_zero

/--
info: 'TopComb.BorelClass.vanishesOn_of_borelCupAction_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelClass.vanishesOn_of_borelCupAction_eq_zero

/--
info: 'TopComb.annihilatorFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.annihilatorFamily

/--
info: 'TopComb.annihilatorFamily_eq_borelFamily_of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.annihilatorFamily_eq_borelFamily_of_field

/--
info: 'TopComb.annihilatorFamily_eq_borelFamily_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.annihilatorFamily_eq_borelFamily_of_retract

/--
info: 'TopComb.borelFamily_subset_annihilatorFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelFamily_subset_annihilatorFamily

/--
info: 'TopComb.coefficientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coefficientMap

/--
info: 'TopComb.coefficientMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coefficientMap_comp

/--
info: 'TopComb.coefficientMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coefficientMap_id

/--
info: 'TopComb.coefficientMap_singularCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coefficientMap_singularCup

/-! ### `InvariantCoverings` -/

/--
info: 'TopComb.Cech.GCovering.dimLE_iff_encard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.dimLE_iff_encard

/--
info: 'TopComb.IsEquivariantlyFinitistic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantlyFinitistic

/--
info: 'TopComb.IsEquivariantlyFinitistic.subMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEquivariantlyFinitistic.subMulAction

/--
info: 'TopComb.borelLocalization_of_isEquivariantlyFinitistic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelLocalization_of_isEquivariantlyFinitistic

/--
info: 'TopComb.isEquivariantlyFinitistic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantlyFinitistic_iff

/--
info: 'TopComb.isEquivariantlyFinitistic_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantlyFinitistic_of_compactSpace

/--
info: 'TopComb.isEquivariantlyFinitistic_of_coveringDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantlyFinitistic_of_coveringDimLE

/--
info: 'TopComb.mem_of_orbitMk_mem_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_orbitMk_mem_image

/--
info: 'TopComb.smul_mem_preimage_orbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_preimage_orbitMk
