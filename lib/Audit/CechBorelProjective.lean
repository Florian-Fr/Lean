module

import TopComb.Algebra.BorelProjectiveBockstein
import TopComb.Algebra.BorelProjectiveGenerator
import TopComb.Algebra.BorelProjectiveIntegral
import TopComb.Algebra.BorelProjectiveSquareEquation
import TopComb.Algebra.BorelProjectiveSquares
import TopComb.CechBorel.ProjectiveBockstein
import TopComb.CechBorel.ProjectiveCircle
import TopComb.CechBorel.ProjectiveCohomologyRing
import TopComb.CechBorel.ProjectiveComponents
import TopComb.CechBorel.ProjectiveDehomogenize
import TopComb.CechBorel.ProjectiveEquations
import TopComb.CechBorel.ProjectiveEquivariantRing
import TopComb.CechBorel.ProjectiveFirstSquare
import TopComb.CechBorel.ProjectiveFixedSet
import TopComb.CechBorel.ProjectiveFourAction
import TopComb.CechBorel.ProjectiveFourCocycle
import TopComb.CechBorel.ProjectiveFourFibre
import TopComb.CechBorel.ProjectiveFourLift
import TopComb.CechBorel.ProjectiveFourReduction
import TopComb.CechBorel.ProjectiveFreeness
import TopComb.CechBorel.ProjectiveGenerator
import TopComb.CechBorel.ProjectiveInequality
import TopComb.CechBorel.ProjectiveIntegral
import TopComb.CechBorel.ProjectiveInvolution
import TopComb.CechBorel.ProjectiveLift
import TopComb.CechBorel.ProjectiveModFour
import TopComb.CechBorel.ProjectivePGroup
import TopComb.CechBorel.ProjectiveReduction
import TopComb.CechBorel.ProjectiveReductionRing
import TopComb.CechBorel.ProjectiveSquares
import TopComb.CechBorel.ProjectiveStructure
import TopComb.CechBorel.ProjectiveTorsion

/-! # Axiom audit of the library: fixed point sets on cohomology projective spaces

Prints the statements on spaces with the Čech cohomology ring of a projective space and on the
fixed point sets of their actions, used for Sections 2, 3 and 5 of Chapter VII of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechBorelProjective.lean`. -/

#check TopComb.degreePart
/-- info: 'TopComb.degreePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart

#check TopComb.degreePart_apply
/-- info: 'TopComb.degreePart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_apply

#check TopComb.degreePart_of_same
/-- info: 'TopComb.degreePart_of_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_of_same

#check TopComb.degreePart_of_ne
/-- info: 'TopComb.degreePart_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_of_ne

#check TopComb.degreePart_degreePart_same
/-- info: 'TopComb.degreePart_degreePart_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_degreePart_same

#check TopComb.degreePart_degreePart_ne
/-- info: 'TopComb.degreePart_degreePart_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_degreePart_ne

#check TopComb.ext_degreePart
/-- info: 'TopComb.ext_degreePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ext_degreePart

#check TopComb.degreePart_mul
/-- info: 'TopComb.degreePart_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_mul

#check TopComb.degreePart_zero_algebraMap
/-- info: 'TopComb.degreePart_zero_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_zero_algebraMap

#check TopComb.degreePart_algebraMap
/-- info: 'TopComb.degreePart_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_algebraMap

#check TopComb.degreePart_mul_mem
/-- info: 'TopComb.degreePart_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_mul_mem

#check TopComb.degreePart_mul_eq_zero
/-- info: 'TopComb.degreePart_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_mul_eq_zero

#check TopComb.exists_eq_of_mem_adjoin
/-- info: 'TopComb.exists_eq_of_mem_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_of_mem_adjoin

#check TopComb.adjoin_component_eq_top
/-- info: 'TopComb.adjoin_component_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.adjoin_component_eq_top

#check TopComb.IsTruncatedGenerator
/-- info: 'TopComb.IsTruncatedGenerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTruncatedGenerator

#check TopComb.IsTruncatedPolynomial
/-- info: 'TopComb.IsTruncatedPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTruncatedPolynomial

#check TopComb.aeval_eq_sum_of_pow_eq_zero
/-- info: 'TopComb.aeval_eq_sum_of_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.aeval_eq_sum_of_pow_eq_zero

#check TopComb.IsTruncatedGenerator.pow_eq_zero
/-- info: 'TopComb.IsTruncatedGenerator.pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTruncatedGenerator.pow_eq_zero

#check TopComb.IsTruncatedGenerator.bijective
/-- info: 'TopComb.IsTruncatedGenerator.bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTruncatedGenerator.bijective

#check TopComb.isTruncatedGenerator_of_bijective
/-- info: 'TopComb.isTruncatedGenerator_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTruncatedGenerator_of_bijective

#check TopComb.IsTruncatedGenerator.finrank_eq
/-- info: 'TopComb.IsTruncatedGenerator.finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTruncatedGenerator.finrank_eq

#check TopComb.degreePart_pow_same
/-- info: 'TopComb.degreePart_pow_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_pow_same

#check TopComb.degreePart_pow_ne
/-- info: 'TopComb.degreePart_pow_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_pow_ne

#check TopComb.degreePart_sum_pow
/-- info: 'TopComb.degreePart_sum_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_sum_pow

#check TopComb.isTruncatedGenerator_of_iff
/-- info: 'TopComb.isTruncatedGenerator_of_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTruncatedGenerator_of_iff

#check TopComb.isTruncatedPolynomial_iff
/-- info: 'TopComb.isTruncatedPolynomial_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTruncatedPolynomial_iff

#check TopComb.isTruncatedGenerator_of_adjoin
/-- info: 'TopComb.isTruncatedGenerator_of_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTruncatedGenerator_of_adjoin

#check TopComb.exists_isTruncatedGenerator
/-- info: 'TopComb.exists_isTruncatedGenerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTruncatedGenerator

#check TopComb.isTruncatedPolynomial_zero
/-- info: 'TopComb.isTruncatedPolynomial_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTruncatedPolynomial_zero

#check TopComb.exists_forall_apply_eq_zero
/-- info: 'TopComb.exists_forall_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_apply_eq_zero

#check TopComb.exists_forall_subsingleton
/-- info: 'TopComb.exists_forall_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_subsingleton

#check TopComb.boundedEquiv
/-- info: 'TopComb.boundedEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundedEquiv

#check TopComb.finrank_eq_sum_of_bounded
/-- info: 'TopComb.finrank_eq_sum_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_eq_sum_of_bounded

#check TopComb.finiteDimensional_of_bounded
/-- info: 'TopComb.finiteDimensional_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteDimensional_of_bounded

#check TopComb.finiteDimensional_degree
/-- info: 'TopComb.finiteDimensional_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteDimensional_degree

#check TopComb.Cech.CohomologyGroup
/-- info: 'TopComb.Cech.CohomologyGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CohomologyGroup

#check TopComb.Cech.ringCup
/-- info: 'TopComb.Cech.ringCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup

#check TopComb.Cech.ringCup_assoc
/-- info: 'TopComb.Cech.ringCup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup_assoc

#check TopComb.Cech.ringCup_one_left
/-- info: 'TopComb.Cech.ringCup_one_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup_one_left

#check TopComb.Cech.ringCup_one_right
/-- info: 'TopComb.Cech.ringCup_one_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup_one_right

#check TopComb.Cech.gradedMk_ringCup
/-- info: 'TopComb.Cech.gradedMk_ringCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedMk_ringCup

#check TopComb.Cech.gOne
/-- info: 'TopComb.Cech.gOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gOne

#check TopComb.Cech.gMul
/-- info: 'TopComb.Cech.gMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gMul

#check TopComb.Cech.gMonoid
/-- info: 'TopComb.Cech.gMonoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gMonoid

#check TopComb.Cech.gRing
/-- info: 'TopComb.Cech.gRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gRing

#check TopComb.Cech.ringUnit
/-- info: 'TopComb.Cech.ringUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringUnit

#check TopComb.Cech.ringCup_unit_left
/-- info: 'TopComb.Cech.ringCup_unit_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup_unit_left

#check TopComb.Cech.ringCup_unit_right
/-- info: 'TopComb.Cech.ringCup_unit_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup_unit_right

#check TopComb.Cech.gAlgebra
/-- info: 'TopComb.Cech.gAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gAlgebra

#check TopComb.Cech.CohomologyRing
/-- info: 'TopComb.Cech.CohomologyRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CohomologyRing

#check TopComb.Cech.of_mul_of_eq
/-- info: 'TopComb.Cech.of_mul_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.of_mul_of_eq

#check TopComb.Cech.of_one
/-- info: 'TopComb.Cech.of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.of_one

#check TopComb.Cech.groupMap
/-- info: 'TopComb.Cech.groupMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap

#check TopComb.Cech.groupMap_cup
/-- info: 'TopComb.Cech.groupMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_cup

#check TopComb.Cech.groupMap_one
/-- info: 'TopComb.Cech.groupMap_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_one

#check TopComb.Cech.groupMap_comp
/-- info: 'TopComb.Cech.groupMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_comp

#check TopComb.Cech.groupMap_id
/-- info: 'TopComb.Cech.groupMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_id

#check TopComb.Cech.cohomologyRingMapAux
/-- info: 'TopComb.Cech.cohomologyRingMapAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMapAux

#check TopComb.Cech.cohomologyRingMap
/-- info: 'TopComb.Cech.cohomologyRingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMap

#check TopComb.Cech.cohomologyRingMap_of
/-- info: 'TopComb.Cech.cohomologyRingMap_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMap_of

#check TopComb.Cech.cohomologyRingMap_apply
/-- info: 'TopComb.Cech.cohomologyRingMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMap_apply

#check TopComb.Cech.cohomologyRingMap_comp
/-- info: 'TopComb.Cech.cohomologyRingMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMap_comp

#check TopComb.Cech.surjective_cohomologyRingMap
/-- info: 'TopComb.Cech.surjective_cohomologyRingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_cohomologyRingMap

#check TopComb.Cech.IsCohomologyProjectiveSpace
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace

#check TopComb.Cech.surjective_groupMap_of_isClopen
/-- info: 'TopComb.Cech.surjective_groupMap_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_groupMap_of_isClopen

#check TopComb.Cech.surjective_cohomologyRingMap_of_isClopen
/-- info: 'TopComb.Cech.surjective_cohomologyRingMap_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_cohomologyRingMap_of_isClopen

#check TopComb.Cech.one_ne_zero_of_nonempty
/-- info: 'TopComb.Cech.one_ne_zero_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_ne_zero_of_nonempty

#check TopComb.Cech.exists_smul_one_eq_of_connectedSpace
/-- info: 'TopComb.Cech.exists_smul_one_eq_of_connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_smul_one_eq_of_connectedSpace

#check TopComb.Cech.exists_algebraMap_eq_of_connectedSpace
/-- info: 'TopComb.Cech.exists_algebraMap_eq_of_connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_algebraMap_eq_of_connectedSpace

#check TopComb.Cech.subsingleton_cohomologyGroup_point
/-- info: 'TopComb.Cech.subsingleton_cohomologyGroup_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomologyGroup_point

#check TopComb.Cech.exists_algebraMap_eq_point
/-- info: 'TopComb.Cech.exists_algebraMap_eq_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_algebraMap_eq_point

#check TopComb.Cech.evalAt
/-- info: 'TopComb.Cech.evalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.evalAt

#check TopComb.Cech.evalAt_of
/-- info: 'TopComb.Cech.evalAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.evalAt_of

#check TopComb.Cech.groupMap_const_of_mem
/-- info: 'TopComb.Cech.groupMap_const_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_const_of_mem

#check TopComb.Cech.evalAt_ne_of_isClopen
/-- info: 'TopComb.Cech.evalAt_ne_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.evalAt_ne_of_isClopen

#check TopComb.Cech.finite_connectedComponents_of_adjoin
/-- info: 'TopComb.Cech.finite_connectedComponents_of_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_connectedComponents_of_adjoin

#check TopComb.Cech.componentSet
/-- info: 'TopComb.Cech.componentSet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.componentSet

#check TopComb.Cech.componentSet_mk
/-- info: 'TopComb.Cech.componentSet_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.componentSet_mk

#check TopComb.Cech.nonempty_componentSet
/-- info: 'TopComb.Cech.nonempty_componentSet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_componentSet

#check TopComb.Cech.isClosed_componentSet
/-- info: 'TopComb.Cech.isClosed_componentSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_componentSet

#check TopComb.Cech.connectedSpace_componentSet
/-- info: 'TopComb.Cech.connectedSpace_componentSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.connectedSpace_componentSet

#check TopComb.Cech.finrank_eq_sum_componentSet
/-- info: 'TopComb.Cech.finrank_eq_sum_componentSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_eq_sum_componentSet

#check TopComb.Cech.exists_projective_components
/-- info: 'TopComb.Cech.exists_projective_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_projective_components

#check TopComb.CechBorel.exists_classifying_generators
/-- info: 'TopComb.CechBorel.exists_classifying_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_classifying_generators

#check TopComb.CechBorel.ClassifyingGenerators
/-- info: 'TopComb.CechBorel.ClassifyingGenerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ClassifyingGenerators

#check TopComb.CechBorel.nonempty_classifyingGenerators
/-- info: 'TopComb.CechBorel.nonempty_classifyingGenerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nonempty_classifyingGenerators

#check TopComb.CechBorel.ClassifyingGenerators.pull
/-- info: 'TopComb.CechBorel.ClassifyingGenerators.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ClassifyingGenerators.pull

#check TopComb.CechBorel.of_act
/-- info: 'TopComb.CechBorel.of_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.of_act

#check TopComb.CechBorel.pull_zero
/-- info: 'TopComb.CechBorel.pull_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pull_zero

#check TopComb.CechBorel.pull_mul
/-- info: 'TopComb.CechBorel.pull_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pull_mul

#check TopComb.CechBorel.pull_mul_odd
/-- info: 'TopComb.CechBorel.pull_mul_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pull_mul_odd

#check TopComb.CechBorel.pull_comm
/-- info: 'TopComb.CechBorel.pull_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pull_comm

#check TopComb.CechBorel.borelRingMap_pull
/-- info: 'TopComb.CechBorel.borelRingMap_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMap_pull

#check TopComb.CechBorel.trivialEquiv
/-- info: 'TopComb.CechBorel.trivialEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialEquiv

#check TopComb.CechBorel.of_trivialEquiv
/-- info: 'TopComb.CechBorel.of_trivialEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.of_trivialEquiv

#check TopComb.CechBorel.dehomogenizeAux
/-- info: 'TopComb.CechBorel.dehomogenizeAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenizeAux

#check TopComb.CechBorel.dehomogenize
/-- info: 'TopComb.CechBorel.dehomogenize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize

#check TopComb.CechBorel.dehomogenize_of_trivialEquiv
/-- info: 'TopComb.CechBorel.dehomogenize_of_trivialEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_of_trivialEquiv

#check TopComb.CechBorel.injective_dehomogenize_of
/-- info: 'TopComb.CechBorel.injective_dehomogenize_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_dehomogenize_of

#check TopComb.CechBorel.dehomogenize_pull_mul_base
/-- info: 'TopComb.CechBorel.dehomogenize_pull_mul_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_pull_mul_base

#check TopComb.CechBorel.borelRing_induction
/-- info: 'TopComb.CechBorel.borelRing_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRing_induction

#check TopComb.CechBorel.dehomogenize_one
/-- info: 'TopComb.CechBorel.dehomogenize_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_one

#check TopComb.CechBorel.dehomogenize_pull_mul
/-- info: 'TopComb.CechBorel.dehomogenize_pull_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_pull_mul

#check TopComb.CechBorel.dehomogenize_pull
/-- info: 'TopComb.CechBorel.dehomogenize_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_pull

#check TopComb.CechBorel.evenPart
/-- info: 'TopComb.CechBorel.evenPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evenPart

#check TopComb.CechBorel.one_mem_evenPart
/-- info: 'TopComb.CechBorel.one_mem_evenPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.one_mem_evenPart

#check TopComb.CechBorel.dehomogenize_mul
/-- info: 'TopComb.CechBorel.dehomogenize_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_mul

#check TopComb.CechBorel.dehomogenize_pow
/-- info: 'TopComb.CechBorel.dehomogenize_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_pow

#check TopComb.CechBorel.BorelGroup
/-- info: 'TopComb.CechBorel.BorelGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.BorelGroup

#check TopComb.CechBorel.borelCup
/-- info: 'TopComb.CechBorel.borelCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelCup

#check TopComb.CechBorel.borelOne
/-- info: 'TopComb.CechBorel.borelOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelOne

#check TopComb.CechBorel.borelCup_assoc
/-- info: 'TopComb.CechBorel.borelCup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelCup_assoc

#check TopComb.CechBorel.borelCup_one_left
/-- info: 'TopComb.CechBorel.borelCup_one_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelCup_one_left

#check TopComb.CechBorel.borelCup_one_right
/-- info: 'TopComb.CechBorel.borelCup_one_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelCup_one_right

#check TopComb.CechBorel.gradedMk_borelCup
/-- info: 'TopComb.CechBorel.gradedMk_borelCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.gradedMk_borelCup

#check TopComb.CechBorel.borelGOne
/-- info: 'TopComb.CechBorel.borelGOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGOne

#check TopComb.CechBorel.borelGMul
/-- info: 'TopComb.CechBorel.borelGMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGMul

#check TopComb.CechBorel.borelGMonoid
/-- info: 'TopComb.CechBorel.borelGMonoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGMonoid

#check TopComb.CechBorel.borelGRing
/-- info: 'TopComb.CechBorel.borelGRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGRing

#check TopComb.CechBorel.borelUnit
/-- info: 'TopComb.CechBorel.borelUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelUnit

#check TopComb.CechBorel.borelCup_unit_left
/-- info: 'TopComb.CechBorel.borelCup_unit_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelCup_unit_left

#check TopComb.CechBorel.borelCup_unit_right
/-- info: 'TopComb.CechBorel.borelCup_unit_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelCup_unit_right

#check TopComb.CechBorel.borelGAlgebra
/-- info: 'TopComb.CechBorel.borelGAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGAlgebra

#check TopComb.CechBorel.BorelRing
/-- info: 'TopComb.CechBorel.BorelRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.BorelRing

#check TopComb.CechBorel.borelOf_mul_of_eq
/-- info: 'TopComb.CechBorel.borelOf_mul_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelOf_mul_of_eq

#check TopComb.CechBorel.borelOf_one
/-- info: 'TopComb.CechBorel.borelOf_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelOf_one

#check TopComb.CechBorel.borelOf_mul_comm
/-- info: 'TopComb.CechBorel.borelOf_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelOf_mul_comm

#check TopComb.CechBorel.borelGroupMap
/-- info: 'TopComb.CechBorel.borelGroupMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGroupMap

#check TopComb.CechBorel.borelGroupMap_cup
/-- info: 'TopComb.CechBorel.borelGroupMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGroupMap_cup

#check TopComb.CechBorel.borelGroupMap_one
/-- info: 'TopComb.CechBorel.borelGroupMap_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelGroupMap_one

#check TopComb.CechBorel.borelRingMapAux
/-- info: 'TopComb.CechBorel.borelRingMapAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMapAux

#check TopComb.CechBorel.borelRingMap
/-- info: 'TopComb.CechBorel.borelRingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMap

#check TopComb.CechBorel.borelRingMap_of
/-- info: 'TopComb.CechBorel.borelRingMap_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMap_of

#check TopComb.CechBorel.trivialGroupIso_ringCup
/-- info: 'TopComb.CechBorel.trivialGroupIso_ringCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso_ringCup

#check TopComb.CechBorel.trivialGroupIso_hom_inv
/-- info: 'TopComb.CechBorel.trivialGroupIso_hom_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso_hom_inv

#check TopComb.CechBorel.trivialGroupIso_inv_hom
/-- info: 'TopComb.CechBorel.trivialGroupIso_inv_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso_inv_hom

#check TopComb.CechBorel.trivialGroupIso_one
/-- info: 'TopComb.CechBorel.trivialGroupIso_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso_one

#check TopComb.CechBorel.toCech_borelCup
/-- info: 'TopComb.CechBorel.toCech_borelCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_borelCup

#check TopComb.CechBorel.toCech_borelOne
/-- info: 'TopComb.CechBorel.toCech_borelOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_borelOne

#check TopComb.CechBorel.fibreRingMapAux
/-- info: 'TopComb.CechBorel.fibreRingMapAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreRingMapAux

#check TopComb.CechBorel.fibreRingMap
/-- info: 'TopComb.CechBorel.fibreRingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreRingMap

#check TopComb.CechBorel.fibreRingMap_of
/-- info: 'TopComb.CechBorel.fibreRingMap_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreRingMap_of

#check TopComb.CechBorel.fromBase_ringCup
/-- info: 'TopComb.CechBorel.fromBase_ringCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase_ringCup

#check TopComb.CechBorel.fromBase_one
/-- info: 'TopComb.CechBorel.fromBase_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase_one

#check TopComb.CechBorel.baseRingMapAux
/-- info: 'TopComb.CechBorel.baseRingMapAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.baseRingMapAux

#check TopComb.CechBorel.baseRingMap
/-- info: 'TopComb.CechBorel.baseRingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.baseRingMap

#check TopComb.CechBorel.baseRingMap_of
/-- info: 'TopComb.CechBorel.baseRingMap_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.baseRingMap_of

#check TopComb.CechBorel.trivialEquiv_apply
/-- info: 'TopComb.CechBorel.trivialEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialEquiv_apply

#check TopComb.CechBorel.sum_finrank_le_of_surjective
/-- info: 'TopComb.CechBorel.sum_finrank_le_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_finrank_le_of_surjective

#check TopComb.CechBorel.act_trivialEquiv
/-- info: 'TopComb.CechBorel.act_trivialEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_trivialEquiv

#check TopComb.CechBorel.toFixedSub
/-- info: 'TopComb.CechBorel.toFixedSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toFixedSub

#check TopComb.CechBorel.toFixedSub_act
/-- info: 'TopComb.CechBorel.toFixedSub_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toFixedSub_act

#check TopComb.CechBorel.bijective_toFixedSub_iff
/-- info: 'TopComb.CechBorel.bijective_toFixedSub_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_toFixedSub_iff

#check TopComb.CechBorel.exists_lifts
/-- info: 'TopComb.CechBorel.exists_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lifts

#check TopComb.CechBorel.sum_finrank_fixed_le
/-- info: 'TopComb.CechBorel.sum_finrank_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_finrank_fixed_le

#check TopComb.CechBorel.tsum_rank_fixed_le
/-- info: 'TopComb.CechBorel.tsum_rank_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tsum_rank_fixed_le

#check TopComb.CechBorel.subsingleton_fixed_of_odd
/-- info: 'TopComb.CechBorel.subsingleton_fixed_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_fixed_of_odd

#check TopComb.CechBorel.exists_invariant_ne_zero
/-- info: 'TopComb.CechBorel.exists_invariant_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_invariant_ne_zero

#check TopComb.CechBorel.subsingleton_coefficients
/-- info: 'TopComb.CechBorel.subsingleton_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_coefficients

#check TopComb.CechBorel.subsingleton_HG_of_forall_le
/-- info: 'TopComb.CechBorel.subsingleton_HG_of_forall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_HG_of_forall_le

#check TopComb.CechBorel.surjective_toCech_of_lowest
/-- info: 'TopComb.CechBorel.surjective_toCech_of_lowest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.surjective_toCech_of_lowest

#check TopComb.CechBorel.even_tsub
/-- info: 'TopComb.CechBorel.even_tsub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.even_tsub

#check TopComb.CechBorel.dehomogenize_of_apply_of_gt
/-- info: 'TopComb.CechBorel.dehomogenize_of_apply_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_of_apply_of_gt

#check TopComb.CechBorel.fibreRingMap_pull
/-- info: 'TopComb.CechBorel.fibreRingMap_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreRingMap_pull

#check TopComb.CechBorel.fibreRingMap_baseRingMap
/-- info: 'TopComb.CechBorel.fibreRingMap_baseRingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreRingMap_baseRingMap

#check TopComb.CechBorel.dehomogenize_of_apply_self
/-- info: 'TopComb.CechBorel.dehomogenize_of_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_of_apply_self

#check TopComb.CechBorel.of_mem_evenPart
/-- info: 'TopComb.CechBorel.of_mem_evenPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.of_mem_evenPart

#check TopComb.CechBorel.of_mul_self_eq_zero
/-- info: 'TopComb.CechBorel.of_mul_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.of_mul_self_eq_zero

#check TopComb.CechBorel.tsum_rank_lt_top
/-- info: 'TopComb.CechBorel.tsum_rank_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tsum_rank_lt_top

#check TopComb.CechBorel.exists_fixedSub_projective_components
/-- info: 'TopComb.CechBorel.exists_fixedSub_projective_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fixedSub_projective_components

#check TopComb.CechBorel.finrank_cohomologyGroup_eq_one
/-- info: 'TopComb.CechBorel.finrank_cohomologyGroup_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_cohomologyGroup_eq_one

#check TopComb.CechBorel.bijective_of_finrank_one
/-- info: 'TopComb.CechBorel.bijective_of_finrank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_of_finrank_one

#check TopComb.CechBorel.exists_fixed_projective_components
/-- info: 'TopComb.CechBorel.exists_fixed_projective_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fixed_projective_components

#check TopComb.CechBorel.fibreRingMap_apply
/-- info: 'TopComb.CechBorel.fibreRingMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreRingMap_apply

#check TopComb.CechBorel.exists_of_eq_pull_mul_pow
/-- info: 'TopComb.CechBorel.exists_of_eq_pull_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_of_eq_pull_mul_pow

#check TopComb.CechBorel.exists_power_lifts
/-- info: 'TopComb.CechBorel.exists_power_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_power_lifts

#check TopComb.CechBorel.exists_basis_powers
/-- info: 'TopComb.CechBorel.exists_basis_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_basis_powers

#check TopComb.CechBorel.fixedRingMap
/-- info: 'TopComb.CechBorel.fixedRingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedRingMap

#check TopComb.CechBorel.fixedRingMap_of
/-- info: 'TopComb.CechBorel.fixedRingMap_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedRingMap_of

#check TopComb.CechBorel.bijective_borelGroupMap_fixed
/-- info: 'TopComb.CechBorel.bijective_borelGroupMap_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_borelGroupMap_fixed

#check TopComb.CechBorel.bijective_powers_fixed
/-- info: 'TopComb.CechBorel.bijective_powers_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_powers_fixed

#check TopComb.Cech.cohomologyMap_id_eq_ofSubset
/-- info: 'TopComb.Cech.cohomologyMap_id_eq_ofSubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_id_eq_ofSubset

#check TopComb.Cech.injective_ofSubset_singleton
/-- info: 'TopComb.Cech.injective_ofSubset_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_ofSubset_singleton

#check TopComb.Cech.surjective_ofSubset_singleton
/-- info: 'TopComb.Cech.surjective_ofSubset_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_ofSubset_singleton

#check TopComb.CechBorel.toCech_naturality
/-- info: 'TopComb.CechBorel.toCech_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_naturality

#check TopComb.CechBorel.toCech_borelGroupMap
/-- info: 'TopComb.CechBorel.toCech_borelGroupMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_borelGroupMap

#check TopComb.CechBorel.subsingleton_of_bijective_powers
/-- info: 'TopComb.CechBorel.subsingleton_of_bijective_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_of_bijective_powers

#check TopComb.CechBorel.exists_lift_generator
/-- info: 'TopComb.CechBorel.exists_lift_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_generator

#check TopComb.Smith.IsReduction
/-- info: 'TopComb.Smith.IsReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsReduction

#check TopComb.Smith.IsReduction.of_single
/-- info: 'TopComb.Smith.IsReduction.of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsReduction.of_single

#check TopComb.Smith.exists_isReduction
/-- info: 'TopComb.Smith.exists_isReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_isReduction

#check TopComb.Smith.IsReduction.d_comp
/-- info: 'TopComb.Smith.IsReduction.d_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsReduction.d_comp

#check TopComb.Smith.IsReduction.d_comp_eq_zero
/-- info: 'TopComb.Smith.IsReduction.d_comp_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsReduction.d_comp_eq_zero

#check TopComb.Smith.IsReduction.tupleEval
/-- info: 'TopComb.Smith.IsReduction.tupleEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsReduction.tupleEval

#check TopComb.Smith.IsReduction.cupCochain
/-- info: 'TopComb.Smith.IsReduction.cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsReduction.cupCochain

#check TopComb.Smith.isReduction_unitCochain
/-- info: 'TopComb.Smith.isReduction_unitCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isReduction_unitCochain

#check TopComb.Cech.nerveModCohomologyIso_homologyπ
/-- info: 'TopComb.Cech.nerveModCohomologyIso_homologyπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveModCohomologyIso_homologyπ

#check TopComb.Cech.reduceHom
/-- info: 'TopComb.Cech.reduceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceHom

#check TopComb.Cech.reduceHom_toCohomology
/-- info: 'TopComb.Cech.reduceHom_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceHom_toCohomology

#check TopComb.Cech.exists_isReduction_cycles
/-- info: 'TopComb.Cech.exists_isReduction_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isReduction_cycles

#check TopComb.Cech.reduceHom_cup
/-- info: 'TopComb.Cech.reduceHom_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceHom_cup

#check TopComb.Cech.reduceHom_one
/-- info: 'TopComb.Cech.reduceHom_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceHom_one

#check TopComb.Cech.reduceHom_groupMap
/-- info: 'TopComb.Cech.reduceHom_groupMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceHom_groupMap

#check TopComb.Cech.reduceHom_eq_zero_iff
/-- info: 'TopComb.Cech.reduceHom_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceHom_eq_zero_iff

#check TopComb.Cech.surjective_reduceHom
/-- info: 'TopComb.Cech.surjective_reduceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_reduceHom

#check TopComb.Cech.reduceRingHom
/-- info: 'TopComb.Cech.reduceRingHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceRingHom

#check TopComb.Cech.reduceRingHom_of
/-- info: 'TopComb.Cech.reduceRingHom_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceRingHom_of

#check TopComb.Cech.reduceRingHom_apply
/-- info: 'TopComb.Cech.reduceRingHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceRingHom_apply

#check TopComb.Cech.reduceRingHom_smul
/-- info: 'TopComb.Cech.reduceRingHom_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceRingHom_smul

#check TopComb.Cech.reduceRingHom_eq_zero_iff
/-- info: 'TopComb.Cech.reduceRingHom_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceRingHom_eq_zero_iff

#check TopComb.eq_top_of_forall_prime
/-- info: 'TopComb.eq_top_of_forall_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_top_of_forall_prime

#check TopComb.bijective_of_forall_prime
/-- info: 'TopComb.bijective_of_forall_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_of_forall_prime

#check TopComb.exists_forall_prime_torsion
/-- info: 'TopComb.exists_forall_prime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_prime_torsion

#check TopComb.exists_generator_of_finrank_one
/-- info: 'TopComb.exists_generator_of_finrank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_generator_of_finrank_one

#check TopComb.sum_mul_smul_pow
/-- info: 'TopComb.sum_mul_smul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mul_smul_pow

#check TopComb.sum_zero_smul_pow
/-- info: 'TopComb.sum_zero_smul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_zero_smul_pow

#check TopComb.exists_smul_eq_of_bijective_powers
/-- info: 'TopComb.exists_smul_eq_of_bijective_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_bijective_powers

#check TopComb.smul_eq_zero_of_bijective_powers
/-- info: 'TopComb.smul_eq_zero_of_bijective_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_zero_of_bijective_powers

#check TopComb.bijective_powers_smul
/-- info: 'TopComb.bijective_powers_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_powers_smul

#check TopComb.Cech.reduceRingHom_sum_pow
/-- info: 'TopComb.Cech.reduceRingHom_sum_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceRingHom_sum_pow

#check TopComb.Cech.bijective_powers_reduce
/-- info: 'TopComb.Cech.bijective_powers_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_powers_reduce

#check TopComb.Cech.IsCohomologyProjectiveSpace.reduce
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.reduce

#check TopComb.Cech.finite_cohomologyRing
/-- info: 'TopComb.Cech.finite_cohomologyRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_cohomologyRing

#check TopComb.Cech.bijective_powers_of_forall_prime
/-- info: 'TopComb.Cech.bijective_powers_of_forall_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_powers_of_forall_prime

#check TopComb.Cech.finrank_mod_eq_finrank_int
/-- info: 'TopComb.Cech.finrank_mod_eq_finrank_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_mod_eq_finrank_int

#check TopComb.Cech.projective_numbers_unique
/-- info: 'TopComb.Cech.projective_numbers_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_numbers_unique

#check TopComb.Cech.isCohomologyProjectiveSpace_int
/-- info: 'TopComb.Cech.isCohomologyProjectiveSpace_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologyProjectiveSpace_int

#check TopComb.Cech.bijective_groupMap_int
/-- info: 'TopComb.Cech.bijective_groupMap_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_groupMap_int

#check TopComb.IsTruncatedGenerator.map_algEquiv
/-- info: 'TopComb.IsTruncatedGenerator.map_algEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTruncatedGenerator.map_algEquiv

#check TopComb.Cech.groupMap_homeomorph_symm_apply
/-- info: 'TopComb.Cech.groupMap_homeomorph_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_homeomorph_symm_apply

#check TopComb.Cech.bijective_groupMap_homeomorph
/-- info: 'TopComb.Cech.bijective_groupMap_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_groupMap_homeomorph

#check TopComb.Cech.IsCohomologyProjectiveSpace.of_homeomorph
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.of_homeomorph

#check TopComb.Cech.IsCohomologyProjectiveSpace.zero_degree
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.zero_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.zero_degree

#check TopComb.CechBorel.IsProjectivePiece
/-- info: 'TopComb.CechBorel.IsProjectivePiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsProjectivePiece

#check TopComb.CechBorel.subsingleton_of_projective_zero
/-- info: 'TopComb.CechBorel.subsingleton_of_projective_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_of_projective_zero

#check TopComb.CechBorel.IsProjectivePiece.comp
/-- info: 'TopComb.CechBorel.IsProjectivePiece.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsProjectivePiece.comp

#check TopComb.CechBorel.IsProjectivePiece.of_homeomorph
/-- info: 'TopComb.CechBorel.IsProjectivePiece.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsProjectivePiece.of_homeomorph

#check TopComb.CechBorel.connectedSpace_of_projective
/-- info: 'TopComb.CechBorel.connectedSpace_of_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.connectedSpace_of_projective

#check TopComb.CechBorel.image_connectedComponentIn
/-- info: 'TopComb.CechBorel.image_connectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.image_connectedComponentIn

#check TopComb.CechBorel.exists_isProjectivePiece_prime
/-- info: 'TopComb.CechBorel.exists_isProjectivePiece_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isProjectivePiece_prime

#check TopComb.CechBorel.exists_isProjectivePiece_of_card
/-- info: 'TopComb.CechBorel.exists_isProjectivePiece_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isProjectivePiece_of_card

#check TopComb.CechBorel.exists_isProjectivePiece_pGroup
/-- info: 'TopComb.CechBorel.exists_isProjectivePiece_pGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isProjectivePiece_pGroup

#check TopComb.Cech.tsum_Ici_zero
/-- info: 'TopComb.Cech.tsum_Ici_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_Ici_zero

#check TopComb.Cech.tsum_rank_pGroup_le_of_card
/-- info: 'TopComb.Cech.tsum_rank_pGroup_le_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rank_pGroup_le_of_card

#check TopComb.Cech.tsum_rank_pGroup_le
/-- info: 'TopComb.Cech.tsum_rank_pGroup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rank_pGroup_le

#check TopComb.Cech.tsum_rank_eq_finrank
/-- info: 'TopComb.Cech.tsum_rank_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_rank_eq_finrank

#check TopComb.Cech.torsion_free_of_tsum_rank_le
/-- info: 'TopComb.Cech.torsion_free_of_tsum_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torsion_free_of_tsum_rank_le

#check TopComb.Cech.exists_retraction_of_isClopen
/-- info: 'TopComb.Cech.exists_retraction_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_retraction_of_isClopen

#check TopComb.Cech.cohomologyFG_of_isClopen
/-- info: 'TopComb.Cech.cohomologyFG_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_of_isClopen

#check TopComb.Cech.torsion_free_of_isClopen
/-- info: 'TopComb.Cech.torsion_free_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torsion_free_of_isClopen

#check TopComb.CechBorel.card_circleRoots
/-- info: 'TopComb.CechBorel.card_circleRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_circleRoots

#check TopComb.CechBorel.fixedPoints_circleRoots
/-- info: 'TopComb.CechBorel.fixedPoints_circleRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedPoints_circleRoots

#check TopComb.CechBorel.exists_homeomorph_componentSet
/-- info: 'TopComb.CechBorel.exists_homeomorph_componentSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_homeomorph_componentSet

#check TopComb.CechBorel.exists_isProjectivePiece_componentSet
/-- info: 'TopComb.CechBorel.exists_isProjectivePiece_componentSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isProjectivePiece_componentSet

#check TopComb.CechBorel.tsum_rank_projective
/-- info: 'TopComb.CechBorel.tsum_rank_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tsum_rank_projective

#check TopComb.CechBorel.gradedEulerChar_projective
/-- info: 'TopComb.CechBorel.gradedEulerChar_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.gradedEulerChar_projective

#check TopComb.CechBorel.abs_gradedEulerChar_le
/-- info: 'TopComb.CechBorel.abs_gradedEulerChar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.abs_gradedEulerChar_le

#check TopComb.CechBorel.cohomologyFG_projective
/-- info: 'TopComb.CechBorel.cohomologyFG_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyFG_projective

#check TopComb.CechBorel.tsum_rank_circle_le
/-- info: 'TopComb.CechBorel.tsum_rank_circle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tsum_rank_circle_le

#check TopComb.CechBorel.gradedEulerChar_circle_modEq
/-- info: 'TopComb.CechBorel.gradedEulerChar_circle_modEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.gradedEulerChar_circle_modEq

#check TopComb.CechBorel.exists_circle_fixed_projective_components
/-- info: 'TopComb.CechBorel.exists_circle_fixed_projective_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_circle_fixed_projective_components

#check TopComb.Cech.fourCoeff
/-- info: 'TopComb.Cech.fourCoeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourCoeff

#check TopComb.Cech.twoToFour
/-- info: 'TopComb.Cech.twoToFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.twoToFour

#check TopComb.Cech.fourToTwo
/-- info: 'TopComb.Cech.fourToTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourToTwo

#check TopComb.Cech.fourShortComplex
/-- info: 'TopComb.Cech.fourShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourShortComplex

#check TopComb.Cech.fourShortComplex_shortExact
/-- info: 'TopComb.Cech.fourShortComplex_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourShortComplex_shortExact

#check TopComb.Cech.fourToTwo_comp_twoToFour
/-- info: 'TopComb.Cech.fourToTwo_comp_twoToFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fourToTwo_comp_twoToFour

#check TopComb.Cech.nonempty_addEquiv_zmod_four
/-- info: 'TopComb.Cech.nonempty_addEquiv_zmod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_addEquiv_zmod_four

#check TopComb.Cech.IsCohomologyProjectiveSpace.nonempty_addEquiv_modFour
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.nonempty_addEquiv_modFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.nonempty_addEquiv_modFour

#check TopComb.SquareFamily.add_self_ring
/-- info: 'TopComb.SquareFamily.add_self_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.add_self_ring

#check TopComb.SquareFamily.zero_mul_add_mul_zero
/-- info: 'TopComb.SquareFamily.zero_mul_add_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.zero_mul_add_mul_zero

#check TopComb.SquareFamily.degreePart_mul_self
/-- info: 'TopComb.SquareFamily.degreePart_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.degreePart_mul_self

#check TopComb.SquareFamily.degreePart_two_mul_mul_self
/-- info: 'TopComb.SquareFamily.degreePart_two_mul_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.degreePart_two_mul_mul_self

#check TopComb.SquareFamily.root_of_total
/-- info: 'TopComb.SquareFamily.root_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.root_of_total

#check TopComb.SquareFamily.coeff_eq_zero_of_total
/-- info: 'TopComb.SquareFamily.coeff_eq_zero_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.coeff_eq_zero_of_total

#check TopComb.SquareFamily.eq_two_mul_of_total
/-- info: 'TopComb.SquareFamily.eq_two_mul_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.eq_two_mul_of_total

#check TopComb.SquareFamily.degreePart_weight
/-- info: 'TopComb.SquareFamily.degreePart_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.degreePart_weight

#check TopComb.SquareFamily.coeff_eq_zero_of_first
/-- info: 'TopComb.SquareFamily.coeff_eq_zero_of_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.coeff_eq_zero_of_first

#check TopComb.SquareFamily.coeff_eq_one_of_first
/-- info: 'TopComb.SquareFamily.coeff_eq_one_of_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.coeff_eq_one_of_first

#check TopComb.SquareFamily
/-- info: 'TopComb.SquareFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily

#check TopComb.SquareFamily.single
/-- info: 'TopComb.SquareFamily.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.single

#check TopComb.SquareFamily.single_of
/-- info: 'TopComb.SquareFamily.single_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.single_of

#check TopComb.SquareFamily.single_of_eq_zero
/-- info: 'TopComb.SquareFamily.single_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.single_of_eq_zero

#check TopComb.SquareFamily.single_of_self
/-- info: 'TopComb.SquareFamily.single_of_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.single_of_self

#check TopComb.SquareFamily.single_zero
/-- info: 'TopComb.SquareFamily.single_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.single_zero

#check TopComb.SquareFamily.single_mul
/-- info: 'TopComb.SquareFamily.single_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.single_mul

#check TopComb.SquareFamily.single_one_mul
/-- info: 'TopComb.SquareFamily.single_one_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.single_one_mul

#check TopComb.SquareFamily.total
/-- info: 'TopComb.SquareFamily.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.total

#check TopComb.SquareFamily.total_of
/-- info: 'TopComb.SquareFamily.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.total_of

#check TopComb.SquareFamily.total_mul
/-- info: 'TopComb.SquareFamily.total_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.total_mul

#check TopComb.SquareFamily.total_one
/-- info: 'TopComb.SquareFamily.total_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.total_one

#check TopComb.SquareFamily.total_pow
/-- info: 'TopComb.SquareFamily.total_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.total_pow

#check TopComb.SquareFamily.degreePart_single
/-- info: 'TopComb.SquareFamily.degreePart_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.degreePart_single

#check TopComb.SquareFamily.degreePart_single_of_lt
/-- info: 'TopComb.SquareFamily.degreePart_single_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.degreePart_single_of_lt

#check TopComb.SquareFamily.degreePart_total_of
/-- info: 'TopComb.SquareFamily.degreePart_total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.degreePart_total_of

#check TopComb.SquareFamily.single_map
/-- info: 'TopComb.SquareFamily.single_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.single_map

#check TopComb.SquareFamily.total_map
/-- info: 'TopComb.SquareFamily.total_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareFamily.total_map

#check TopComb.CechBorel.exists_combination
/-- info: 'TopComb.CechBorel.exists_combination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_combination

#check TopComb.CechBorel.fixedValue
/-- info: 'TopComb.CechBorel.fixedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedValue

#check TopComb.CechBorel.dehomogenize_fixed_combination
/-- info: 'TopComb.CechBorel.dehomogenize_fixed_combination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_fixed_combination

#check TopComb.CechBorel.fixedValue_apply_of_gt
/-- info: 'TopComb.CechBorel.fixedValue_apply_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedValue_apply_of_gt

#check TopComb.CechBorel.fixedValue_apply_self
/-- info: 'TopComb.CechBorel.fixedValue_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedValue_apply_self

#check TopComb.CechBorel.exists_total_equation
/-- info: 'TopComb.CechBorel.exists_total_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_total_equation

#check TopComb.CechBorel.first_equation
/-- info: 'TopComb.CechBorel.first_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.first_equation

#check TopComb.Cech.evalAt_degreePart_zero
/-- info: 'TopComb.Cech.evalAt_degreePart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.evalAt_degreePart_zero

#check TopComb.Cech.value_ne_of_adjoin
/-- info: 'TopComb.Cech.value_ne_of_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.value_ne_of_adjoin

#check TopComb.CechBorel.zmod_two_mul_self
/-- info: 'TopComb.CechBorel.zmod_two_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.zmod_two_mul_self

#check TopComb.CechBorel.zmod_two_eq_one
/-- info: 'TopComb.CechBorel.zmod_two_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.zmod_two_eq_one

#check TopComb.CechBorel.exists_smul_eq_of_generator
/-- info: 'TopComb.CechBorel.exists_smul_eq_of_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_smul_eq_of_generator

#check TopComb.CechBorel.bijective_powers_fixedValue
/-- info: 'TopComb.CechBorel.bijective_powers_fixedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_powers_fixedValue

#check TopComb.CechBorel.exists_generator_of_connected
/-- info: 'TopComb.CechBorel.exists_generator_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_generator_of_connected

#check TopComb.CechBorel.exists_components_of_not_connected
/-- info: 'TopComb.CechBorel.exists_components_of_not_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_components_of_not_connected

#check TopComb.CechBorel.odd_of_fixedPoints_eq_empty
/-- info: 'TopComb.CechBorel.odd_of_fixedPoints_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.odd_of_fixedPoints_eq_empty

#check TopComb.CechBorel.exists_involution_fixed
/-- info: 'TopComb.CechBorel.exists_involution_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_involution_fixed

#check TopComb.sum_antidiagonal_eq_sum_univ_fin
/-- info: 'TopComb.sum_antidiagonal_eq_sum_univ_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_antidiagonal_eq_sum_univ_fin

#check TopComb.Cech.of_sq
/-- info: 'TopComb.Cech.of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.of_sq

#check TopComb.Cech.cechSquares
/-- info: 'TopComb.Cech.cechSquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechSquares

#check TopComb.Cech.cohomologyRingMap_total
/-- info: 'TopComb.Cech.cohomologyRingMap_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMap_total

#check TopComb.Cech.cohomologyRingMap_single
/-- info: 'TopComb.Cech.cohomologyRingMap_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMap_single

#check TopComb.CechBorel.of_sq
/-- info: 'TopComb.CechBorel.of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.of_sq

#check TopComb.CechBorel.borelSquares
/-- info: 'TopComb.CechBorel.borelSquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelSquares

#check TopComb.CechBorel.borelRingMap_total
/-- info: 'TopComb.CechBorel.borelRingMap_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMap_total

#check TopComb.CechBorel.borelRingMap_single
/-- info: 'TopComb.CechBorel.borelRingMap_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMap_single

#check TopComb.CechBorel.baseRingMap_total
/-- info: 'TopComb.CechBorel.baseRingMap_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.baseRingMap_total

#check TopComb.CechBorel.baseRingMap_single
/-- info: 'TopComb.CechBorel.baseRingMap_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.baseRingMap_single

#check TopComb.CechBorel.single_one_pull_one
/-- info: 'TopComb.CechBorel.single_one_pull_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.single_one_pull_one

#check TopComb.CechBorel.total_pull_one
/-- info: 'TopComb.CechBorel.total_pull_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.total_pull_one

#check TopComb.CechBorel.single_one_pull
/-- info: 'TopComb.CechBorel.single_one_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.single_one_pull

#check TopComb.CechBorel.mem_evenPart_two
/-- info: 'TopComb.CechBorel.mem_evenPart_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_evenPart_two

#check TopComb.CechBorel.dehomogenize_mul_two
/-- info: 'TopComb.CechBorel.dehomogenize_mul_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_mul_two

#check TopComb.CechBorel.dehomogenize_base
/-- info: 'TopComb.CechBorel.dehomogenize_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_base

#check TopComb.CechBorel.dehomogenize_total_pull
/-- info: 'TopComb.CechBorel.dehomogenize_total_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_total_pull

#check TopComb.CechBorel.dehomogenize_total
/-- info: 'TopComb.CechBorel.dehomogenize_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_total

#check TopComb.CechBorel.dehomogenize_single_one
/-- info: 'TopComb.CechBorel.dehomogenize_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_single_one

#check TopComb.twoSection
/-- info: 'TopComb.twoSection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoSection

#check TopComb.twoInclusion
/-- info: 'TopComb.twoInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoInclusion

#check TopComb.twoInclusion_apply
/-- info: 'TopComb.twoInclusion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoInclusion_apply

#check TopComb.twoInclusion_injective
/-- info: 'TopComb.twoInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoInclusion_injective

#check TopComb.neg_twoInclusion
/-- info: 'TopComb.neg_twoInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_twoInclusion

#check TopComb.twoSection_zero
/-- info: 'TopComb.twoSection_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoSection_zero

#check TopComb.twoSection_add
/-- info: 'TopComb.twoSection_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoSection_add

#check TopComb.neg_twoSection
/-- info: 'TopComb.neg_twoSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_twoSection

#check TopComb.neg_one_pow_twoSection
/-- info: 'TopComb.neg_one_pow_twoSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_pow_twoSection

#check TopComb.alternating_sum_four
/-- info: 'TopComb.alternating_sum_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alternating_sum_four

#check TopComb.quadratic_sum
/-- info: 'TopComb.quadratic_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quadratic_sum

#check TopComb.omitAt
/-- info: 'TopComb.omitAt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omitAt

#check TopComb.omitAt_ne
/-- info: 'TopComb.omitAt_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omitAt_ne

#check TopComb.omitAt_injective
/-- info: 'TopComb.omitAt_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omitAt_injective

#check TopComb.omitThree
/-- info: 'TopComb.omitThree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omitThree

#check TopComb.omitThree_iff
/-- info: 'TopComb.omitThree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.omitThree_iff

#check TopComb.sum_triple_faces
/-- info: 'TopComb.sum_triple_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_triple_faces

#check TopComb.CechBorel.cf_δ_bd
/-- info: 'TopComb.CechBorel.cf_δ_bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cf_δ_bd

#check TopComb.CechBorel.cf2_δ_δ_D
/-- info: 'TopComb.CechBorel.cf2_δ_δ_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cf2_δ_δ_D

#check TopComb.CechBorel.cf2_ndiag_add
/-- info: 'TopComb.CechBorel.cf2_ndiag_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cf2_ndiag_add

#check TopComb.CechBorel.pr_eq_sum_faces
/-- info: 'TopComb.CechBorel.pr_eq_sum_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pr_eq_sum_faces

#check TopComb.CechBorel.extendFin
/-- info: 'TopComb.CechBorel.extendFin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.extendFin

#check TopComb.CechBorel.extendFin_val
/-- info: 'TopComb.CechBorel.extendFin_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.extendFin_val

#check TopComb.CechBorel.sum_range_extendFin
/-- info: 'TopComb.CechBorel.sum_range_extendFin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_range_extendFin

#check TopComb.CechBorel.exists_cupWith_eq
/-- info: 'TopComb.CechBorel.exists_cupWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_cupWith_eq

#check TopComb.CechBorel.exists_alternating_sum_eq
/-- info: 'TopComb.CechBorel.exists_alternating_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_alternating_sum_eq

#check TopComb.CechBorel.alternating_sum_alternating_sum
/-- info: 'TopComb.CechBorel.alternating_sum_alternating_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.alternating_sum_alternating_sum

#check TopComb.CechBorel.val_succAbove
/-- info: 'TopComb.CechBorel.val_succAbove' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.val_succAbove

#check TopComb.CechBorel.neg_one_pow_twoInclusion
/-- info: 'TopComb.CechBorel.neg_one_pow_twoInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.neg_one_pow_twoInclusion

#check TopComb.CechBorel.alternating_sum_twoSection
/-- info: 'TopComb.CechBorel.alternating_sum_twoSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.alternating_sum_twoSection

#check TopComb.CechBorel.first_equation_at
/-- info: 'TopComb.CechBorel.first_equation_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.first_equation_at

#check TopComb.CechBorel.exists_lift_single_one
/-- info: 'TopComb.CechBorel.exists_lift_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_single_one

#check TopComb.CechBorel.first_coefficient
/-- info: 'TopComb.CechBorel.first_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.first_coefficient

#check TopComb.CechBorel.involutionSign
/-- info: 'TopComb.CechBorel.involutionSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involutionSign

#check TopComb.CechBorel.involutionSign_apply
/-- info: 'TopComb.CechBorel.involutionSign_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involutionSign_apply

#check TopComb.CechBorel.eq_of_two_smul_ne_zero
/-- info: 'TopComb.CechBorel.eq_of_two_smul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_of_two_smul_ne_zero

#check TopComb.CechBorel.smulCohomologyMap_four
/-- info: 'TopComb.CechBorel.smulCohomologyMap_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smulCohomologyMap_four

#check TopComb.CechBorel.signCoeff
/-- info: 'TopComb.CechBorel.signCoeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.signCoeff

#check TopComb.CechBorel.signCoeff_apply
/-- info: 'TopComb.CechBorel.signCoeff_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.signCoeff_apply

#check TopComb.CechBorel.down_signCoeff_apply
/-- info: 'TopComb.CechBorel.down_signCoeff_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.down_signCoeff_apply

#check TopComb.CechBorel.down_coboundary_four
/-- info: 'TopComb.CechBorel.down_coboundary_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.down_coboundary_four

#check TopComb.CechBorel.down_coboundary_two
/-- info: 'TopComb.CechBorel.down_coboundary_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.down_coboundary_two

#check TopComb.CechBorel.unit_mul_twoInclusion
/-- info: 'TopComb.CechBorel.unit_mul_twoInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.unit_mul_twoInclusion

#check TopComb.CechBorel.twoInclusion_mul
/-- info: 'TopComb.CechBorel.twoInclusion_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.twoInclusion_mul

#check TopComb.CechBorel.twoInclusion_add_self
/-- info: 'TopComb.CechBorel.twoInclusion_add_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.twoInclusion_add_self

#check TopComb.CechBorel.fourCochain
/-- info: 'TopComb.CechBorel.fourCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fourCochain

#check TopComb.CechBorel.down_fourCochain
/-- info: 'TopComb.CechBorel.down_fourCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.down_fourCochain

#check TopComb.CechBorel.coboundary_fourCochain
/-- info: 'TopComb.CechBorel.coboundary_fourCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_fourCochain

#check TopComb.CechBorel.CoeffHom.forget
/-- info: 'TopComb.CechBorel.CoeffHom.forget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.CoeffHom.forget

#check TopComb.CechBorel.toCechTwisted
/-- info: 'TopComb.CechBorel.toCechTwisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCechTwisted

#check TopComb.CechBorel.cohomologyInMap_forget_smul
/-- info: 'TopComb.CechBorel.cohomologyInMap_forget_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_forget_smul

#check TopComb.CechBorel.smulCohomologyMap_toCechTwisted
/-- info: 'TopComb.CechBorel.smulCohomologyMap_toCechTwisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smulCohomologyMap_toCechTwisted

#check TopComb.CechBorel.two_smul_toCechTwisted_ne_zero
/-- info: 'TopComb.CechBorel.two_smul_toCechTwisted_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.two_smul_toCechTwisted_ne_zero

#check TopComb.CechBorel.exists_four_class
/-- info: 'TopComb.CechBorel.exists_four_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_four_class

#check TopComb.CechBorel.exists_cochain_relation
/-- info: 'TopComb.CechBorel.exists_cochain_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_cochain_relation

#check TopComb.CechBorel.exists_fourCocycle
/-- info: 'TopComb.CechBorel.exists_fourCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fourCocycle

#check TopComb.CechBorel.fourReduction
/-- info: 'TopComb.CechBorel.fourReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fourReduction

#check TopComb.CechBorel.fourHalf
/-- info: 'TopComb.CechBorel.fourHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fourHalf

#check TopComb.CechBorel.twoInclusion_fourHalf
/-- info: 'TopComb.CechBorel.twoInclusion_fourHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.twoInclusion_fourHalf

#check TopComb.CechBorel.fourReduction_twoSection
/-- info: 'TopComb.CechBorel.fourReduction_twoSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fourReduction_twoSection

#check TopComb.CechBorel.twoInclusion_fourReduction
/-- info: 'TopComb.CechBorel.twoInclusion_fourReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.twoInclusion_fourReduction

#check TopComb.CechBorel.fourReduction_two_mul
/-- info: 'TopComb.CechBorel.fourReduction_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fourReduction_two_mul

#check TopComb.CechBorel.fourReduction_alternating_sum
/-- info: 'TopComb.CechBorel.fourReduction_alternating_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fourReduction_alternating_sum

#check TopComb.CechBorel.freeCochain
/-- info: 'TopComb.CechBorel.freeCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.freeCochain

#check TopComb.CechBorel.toCohomologyIn_eq_zero_of_two_smul
/-- info: 'TopComb.CechBorel.toCohomologyIn_eq_zero_of_two_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_eq_zero_of_two_smul
