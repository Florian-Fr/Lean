module

import TopComb.Algebra.GradedPolynomial
import TopComb.CechBorel.QuaternionicCircle
import TopComb.CechBorel.QuaternionicCokernel
import TopComb.CechBorel.QuaternionicComponents
import TopComb.CechBorel.QuaternionicEquation
import TopComb.CechBorel.QuaternionicLinear
import TopComb.CechBorel.QuaternionicPGroup
import TopComb.CechBorel.QuaternionicPrime

/-! # Axiom audit of the library: fixed point sets on spaces of quaternionic type

Prints the statements on actions on spaces with the Čech cohomology ring of a quaternionic
projective space, used for Sections 3 and 5 of Chapter VII of Bredon's *Introduction to Compact
Transformation Groups*, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/QuaternionicType.lean`. -/

#check TopComb.degreePart_mul_eq_zero_of_lt
/-- info: 'TopComb.degreePart_mul_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_mul_eq_zero_of_lt

#check TopComb.exists_aeval_add_algebraMap
/-- info: 'TopComb.exists_aeval_add_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_aeval_add_algebraMap

#check TopComb.degreePart_zero_aeval
/-- info: 'TopComb.degreePart_zero_aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_zero_aeval

#check TopComb.degreePart_aeval_of_lt
/-- info: 'TopComb.degreePart_aeval_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_aeval_of_lt

#check TopComb.aeval_add_algebraMap_quadratic
/-- info: 'TopComb.aeval_add_algebraMap_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.aeval_add_algebraMap_quadratic

#check TopComb.Cech.IsCohomologyProjectiveSpace.zero_degree_ring
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.zero_degree_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.zero_degree_ring

#check TopComb.CechBorel.eq_of_quaternionic_components_circle
/-- info: 'TopComb.CechBorel.eq_of_quaternionic_components_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_of_quaternionic_components_circle

#check TopComb.CechBorel.exists_circle_quaternionic_components
/-- info: 'TopComb.CechBorel.exists_circle_quaternionic_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_circle_quaternionic_components

#check TopComb.CechBorel.generator_pow_ne_zero
/-- info: 'TopComb.CechBorel.generator_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.generator_pow_ne_zero

#check TopComb.CechBorel.pow_ne_zero_of_generator
/-- info: 'TopComb.CechBorel.pow_ne_zero_of_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pow_ne_zero_of_generator

#check TopComb.CechBorel.ringPower_one_of_degrees
/-- info: 'TopComb.CechBorel.ringPower_one_of_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringPower_one_of_degrees

#check TopComb.CechBorel.degreePart_ringPower_eq_zero
/-- info: 'TopComb.CechBorel.degreePart_ringPower_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.degreePart_ringPower_eq_zero

#check TopComb.CechBorel.eval_eq_two_mul
/-- info: 'TopComb.CechBorel.eval_eq_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eval_eq_two_mul

#check TopComb.CechBorel.derivative_eval_eq_one
/-- info: 'TopComb.CechBorel.derivative_eval_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.derivative_eval_eq_one

#check TopComb.CechBorel.derivative_eval_eq_zero
/-- info: 'TopComb.CechBorel.derivative_eval_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.derivative_eval_eq_zero

#check TopComb.CechBorel.quaternionic_equations_three
/-- info: 'TopComb.CechBorel.quaternionic_equations_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.quaternionic_equations_three

#check TopComb.CechBorel.QuaternionicRelations
/-- info: 'TopComb.CechBorel.QuaternionicRelations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations

#check TopComb.CechBorel.exists_quaternionicRelations
/-- info: 'TopComb.CechBorel.exists_quaternionicRelations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_quaternionicRelations

#check TopComb.CechBorel.exists_combination_powers
/-- info: 'TopComb.CechBorel.exists_combination_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_combination_powers

#check TopComb.CechBorel.exists_quaternionic_equation
/-- info: 'TopComb.CechBorel.exists_quaternionic_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_quaternionic_equation

#check TopComb.CechBorel.diagonalUnitary
/-- info: 'TopComb.CechBorel.diagonalUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diagonalUnitary

#check TopComb.CechBorel.diagonalUnitary_smul_apply
/-- info: 'TopComb.CechBorel.diagonalUnitary_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diagonalUnitary_smul_apply

#check TopComb.CechBorel.diagonalUnitary_smul_mk_eq_iff
/-- info: 'TopComb.CechBorel.diagonalUnitary_smul_mk_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diagonalUnitary_smul_mk_eq_iff

#check TopComb.CechBorel.quaternion_re_eq
/-- info: 'TopComb.CechBorel.quaternion_re_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.quaternion_re_eq

#check TopComb.CechBorel.weightedNorm
/-- info: 'TopComb.CechBorel.weightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.weightedNorm

#check TopComb.CechBorel.weightedNorm_mk
/-- info: 'TopComb.CechBorel.weightedNorm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.weightedNorm_mk

#check TopComb.CechBorel.continuous_weightedNorm
/-- info: 'TopComb.CechBorel.continuous_weightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.continuous_weightedNorm

#check TopComb.CechBorel.weightedNorm_eq
/-- info: 'TopComb.CechBorel.weightedNorm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.weightedNorm_eq

#check TopComb.CechBorel.unitVector
/-- info: 'TopComb.CechBorel.unitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.unitVector

#check TopComb.CechBorel.unitVector_apply_self
/-- info: 'TopComb.CechBorel.unitVector_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.unitVector_apply_self

#check TopComb.CechBorel.unitVector_apply_ne
/-- info: 'TopComb.CechBorel.unitVector_apply_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.unitVector_apply_ne

#check TopComb.CechBorel.unitVector_fixed
/-- info: 'TopComb.CechBorel.unitVector_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.unitVector_fixed

#check TopComb.CechBorel.mk_eq_mk_unitVector
/-- info: 'TopComb.CechBorel.mk_eq_mk_unitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mk_eq_mk_unitVector

#check TopComb.CechBorel.isPreconnected_coordinate
/-- info: 'TopComb.CechBorel.isPreconnected_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isPreconnected_coordinate

#check TopComb.CechBorel.card_components_diagonal
/-- info: 'TopComb.CechBorel.card_components_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_components_diagonal

#check TopComb.CechBorel.linearExponent
/-- info: 'TopComb.CechBorel.linearExponent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearExponent

#check TopComb.CechBorel.linearExponent_le
/-- info: 'TopComb.CechBorel.linearExponent_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearExponent_le

#check TopComb.CechBorel.linearExponent_eq
/-- info: 'TopComb.CechBorel.linearExponent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearExponent_eq

#check TopComb.CechBorel.linearEntry
/-- info: 'TopComb.CechBorel.linearEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearEntry

#check TopComb.CechBorel.norm_coeComplex
/-- info: 'TopComb.CechBorel.norm_coeComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.norm_coeComplex

#check TopComb.CechBorel.norm_linearEntry
/-- info: 'TopComb.CechBorel.norm_linearEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.norm_linearEntry

#check TopComb.CechBorel.linearEntry_re
/-- info: 'TopComb.CechBorel.linearEntry_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearEntry_re

#check TopComb.CechBorel.linearEntry_of_le
/-- info: 'TopComb.CechBorel.linearEntry_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearEntry_of_le

#check TopComb.CechBorel.linearEntry_injOn
/-- info: 'TopComb.CechBorel.linearEntry_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearEntry_injOn

#check TopComb.CechBorel.linearEntry_pow
/-- info: 'TopComb.CechBorel.linearEntry_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearEntry_pow

#check TopComb.CechBorel.linearMatrix
/-- info: 'TopComb.CechBorel.linearMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.linearMatrix

#check TopComb.CechBorel.orderOf_linearMatrix
/-- info: 'TopComb.CechBorel.orderOf_linearMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderOf_linearMatrix

#check TopComb.CechBorel.exists_ringPower_ne_zero_of_card
/-- info: 'TopComb.CechBorel.exists_ringPower_ne_zero_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_ringPower_ne_zero_of_card

#check TopComb.CechBorel.fixedPoints_zpowers
/-- info: 'TopComb.CechBorel.fixedPoints_zpowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedPoints_zpowers

#check TopComb.CechBorel.continuousConstSMul_zpowers
/-- info: 'TopComb.CechBorel.continuousConstSMul_zpowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.continuousConstSMul_zpowers

#check TopComb.CechBorel.exists_ringPower_ne_zero
/-- info: 'TopComb.CechBorel.exists_ringPower_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_ringPower_ne_zero

#check TopComb.CechBorel.card_components_le_of_homeomorph
/-- info: 'TopComb.CechBorel.card_components_le_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_components_le_of_homeomorph

#check TopComb.CechBorel.fixedPointOf
/-- info: 'TopComb.CechBorel.fixedPointOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedPointOf

#check TopComb.CechBorel.componentSub
/-- info: 'TopComb.CechBorel.componentSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.componentSub

#check TopComb.CechBorel.mem_fixedPoints_componentSub
/-- info: 'TopComb.CechBorel.mem_fixedPoints_componentSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_fixedPoints_componentSub

#check TopComb.CechBorel.exists_homeomorph_componentSub
/-- info: 'TopComb.CechBorel.exists_homeomorph_componentSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_homeomorph_componentSub

#check TopComb.CechBorel.le_of_bijective_groupMap
/-- info: 'TopComb.CechBorel.le_of_bijective_groupMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.le_of_bijective_groupMap

#check TopComb.CechBorel.bijective_groupMap_comp_homeomorph
/-- info: 'TopComb.CechBorel.bijective_groupMap_comp_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_groupMap_comp_homeomorph

#check TopComb.CechBorel.exists_quaternionic_piece_prime
/-- info: 'TopComb.CechBorel.exists_quaternionic_piece_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_quaternionic_piece_prime

#check TopComb.CechBorel.quaternionic_of_card
/-- info: 'TopComb.CechBorel.quaternionic_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.quaternionic_of_card

#check TopComb.CechBorel.eq_of_quaternionic_components_pGroup
/-- info: 'TopComb.CechBorel.eq_of_quaternionic_components_pGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_of_quaternionic_components_pGroup

#check TopComb.CechBorel.bijective_of_complex_component_pGroup
/-- info: 'TopComb.CechBorel.bijective_of_complex_component_pGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_of_complex_component_pGroup

#check TopComb.CechBorel.exists_square
/-- info: 'TopComb.CechBorel.exists_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_square

#check TopComb.CechBorel.projective_type_unique
/-- info: 'TopComb.CechBorel.projective_type_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.projective_type_unique

#check TopComb.CechBorel.exists_square_ne_zero
/-- info: 'TopComb.CechBorel.exists_square_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_square_ne_zero

#check TopComb.CechBorel.finrank_degree_four
/-- info: 'TopComb.CechBorel.finrank_degree_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_degree_four

#check TopComb.CechBorel.bijective_degree_four_of_two
/-- info: 'TopComb.CechBorel.bijective_degree_four_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_degree_four_of_two

#check TopComb.CechBorel.QuaternionicRelations.coeff_ne_zero
/-- info: 'TopComb.CechBorel.QuaternionicRelations.coeff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.coeff_ne_zero

#check TopComb.CechBorel.QuaternionicRelations.le
/-- info: 'TopComb.CechBorel.QuaternionicRelations.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.le

#check TopComb.CechBorel.QuaternionicRelations.eq_of_forall_eq
/-- info: 'TopComb.CechBorel.QuaternionicRelations.eq_of_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.eq_of_forall_eq

#check TopComb.CechBorel.QuaternionicRelations.card_eq
/-- info: 'TopComb.CechBorel.QuaternionicRelations.card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.card_eq

#check TopComb.CechBorel.QuaternionicRelations.card_le_of
/-- info: 'TopComb.CechBorel.QuaternionicRelations.card_le_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.card_le_of

#check TopComb.CechBorel.QuaternionicRelations.card_eq_of_coeff_eq_zero
/-- info: 'TopComb.CechBorel.QuaternionicRelations.card_eq_of_coeff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.card_eq_of_coeff_eq_zero

#check TopComb.CechBorel.eval_quadratic
/-- info: 'TopComb.CechBorel.eval_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eval_quadratic

#check TopComb.CechBorel.QuaternionicRelations.eq_of_four
/-- info: 'TopComb.CechBorel.QuaternionicRelations.eq_of_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.eq_of_four

#check TopComb.CechBorel.QuaternionicRelations.eq_of_coeff_eq_zero
/-- info: 'TopComb.CechBorel.QuaternionicRelations.eq_of_coeff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.eq_of_coeff_eq_zero

#check TopComb.CechBorel.QuaternionicCondition
/-- info: 'TopComb.CechBorel.QuaternionicCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicCondition

#check TopComb.CechBorel.QuaternionicRelations.groupMap_ne_zero
/-- info: 'TopComb.CechBorel.QuaternionicRelations.groupMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.groupMap_ne_zero

#check TopComb.CechBorel.QuaternionicRelations.condition
/-- info: 'TopComb.CechBorel.QuaternionicRelations.condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.QuaternionicRelations.condition

#check TopComb.CechBorel.finite_components_of_eq_empty
/-- info: 'TopComb.CechBorel.finite_components_of_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finite_components_of_eq_empty

#check TopComb.CechBorel.card_components_le
/-- info: 'TopComb.CechBorel.card_components_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_components_le

#check TopComb.CechBorel.card_components_le_succ
/-- info: 'TopComb.CechBorel.card_components_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_components_le_succ

#check TopComb.CechBorel.card_components_le_of_generator
/-- info: 'TopComb.CechBorel.card_components_le_of_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_components_le_of_generator

#check TopComb.CechBorel.quaternionicCondition_of_generator
/-- info: 'TopComb.CechBorel.quaternionicCondition_of_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.quaternionicCondition_of_generator

#check TopComb.CechBorel.ringPower_eq_two_smul
/-- info: 'TopComb.CechBorel.ringPower_eq_two_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringPower_eq_two_smul

#check TopComb.CechBorel.eq_of_quaternionic_components
/-- info: 'TopComb.CechBorel.eq_of_quaternionic_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_of_quaternionic_components

#check TopComb.CechBorel.exists_type_component
/-- info: 'TopComb.CechBorel.exists_type_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_type_component

#check TopComb.CechBorel.bijective_of_complex_component
/-- info: 'TopComb.CechBorel.bijective_of_complex_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_of_complex_component

#check TopComb.finite_quotient_of_surjective_mod_aux
/-- info: 'TopComb.finite_quotient_of_surjective_mod_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_quotient_of_surjective_mod_aux

#check TopComb.finite_quotient_of_surjective_mod
/-- info: 'TopComb.finite_quotient_of_surjective_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_quotient_of_surjective_mod

#check TopComb.CechBorel.bijective_groupMap_of_eq_univ
/-- info: 'TopComb.CechBorel.bijective_groupMap_of_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_groupMap_of_eq_univ

#check TopComb.CechBorel.exists_isProjectivePiece_two
/-- info: 'TopComb.CechBorel.exists_isProjectivePiece_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_isProjectivePiece_two

#check TopComb.CechBorel.quaternionic_two_of_card
/-- info: 'TopComb.CechBorel.quaternionic_two_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.quaternionic_two_of_card

#check TopComb.CechBorel.bijective_of_complex_component_two
/-- info: 'TopComb.CechBorel.bijective_of_complex_component_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_of_complex_component_two

#check TopComb.CechBorel.bijective_of_complex_component_three
/-- info: 'TopComb.CechBorel.bijective_of_complex_component_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_of_complex_component_three

#check TopComb.CechBorel.exists_generator_int
/-- info: 'TopComb.CechBorel.exists_generator_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_generator_int

#check TopComb.CechBorel.finite_cokernel_of_surjective_mod
/-- info: 'TopComb.CechBorel.finite_cokernel_of_surjective_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finite_cokernel_of_surjective_mod

#check TopComb.CechBorel.finite_cokernel_circle
/-- info: 'TopComb.CechBorel.finite_cokernel_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finite_cokernel_circle
