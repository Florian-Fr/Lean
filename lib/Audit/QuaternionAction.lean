module

import TopComb.Cohomology.QuaternionCoefficients
import TopComb.Cohomology.QuaternionPairs

/-! Quaternion actions, tom Dieck III(4.32)–(4.34). -/

#check @TopComb.QuaternionAction.is_two_group
/--
info: 'TopComb.QuaternionAction.is_two_group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.is_two_group

#check @TopComb.QuaternionAction.involution_mem
/--
info: 'TopComb.QuaternionAction.involution_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.involution_mem

#check @TopComb.QuaternionAction.order_eight_subgroup
/--
info: 'TopComb.QuaternionAction.order_eight_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.order_eight_subgroup

#check @TopComb.QuaternionAction.centralElement
/--
info: 'TopComb.QuaternionAction.centralElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.centralElement

#check @TopComb.QuaternionAction.centralElement_spec
/--
info: 'TopComb.QuaternionAction.centralElement_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.centralElement_spec

#check @TopComb.QuaternionAction.centralHom
/--
info: 'TopComb.QuaternionAction.centralHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.centralHom

#check @TopComb.QuaternionAction.centralHom_generator
/--
info: 'TopComb.QuaternionAction.centralHom_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.centralHom_generator

#check @TopComb.QuaternionAction.centralAction
/--
info: 'TopComb.QuaternionAction.centralAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.centralAction

#check @TopComb.QuaternionAction.continuous_central
/--
info: 'TopComb.QuaternionAction.continuous_central' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.continuous_central

#check @TopComb.QuaternionAction.generator
/--
info: 'TopComb.QuaternionAction.generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.generator

#check @TopComb.QuaternionAction.centralSet
/--
info: 'TopComb.QuaternionAction.centralSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.centralSet

#check @TopComb.QuaternionAction.cyclic_eq_diff
/--
info: 'TopComb.QuaternionAction.cyclic_eq_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.cyclic_eq_diff

#check @TopComb.QuaternionAction.diff_eq_step
/--
info: 'TopComb.QuaternionAction.diff_eq_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.diff_eq_step

#check @TopComb.QuaternionAction.second
/--
info: 'TopComb.QuaternionAction.second' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.second

#check @TopComb.QuaternionAction.fixedCover
/--
info: 'TopComb.QuaternionAction.fixedCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.fixedCover

#check @TopComb.QuaternionAction.diff_second
/--
info: 'TopComb.QuaternionAction.diff_second' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.diff_second

#check @TopComb.QuaternionAction.fixed_second
/--
info: 'TopComb.QuaternionAction.fixed_second' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.fixed_second

#check @TopComb.QuaternionAction.strict_descent
/--
info: 'TopComb.QuaternionAction.strict_descent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.strict_descent

#check @TopComb.QuaternionAction.negligible_add
/--
info: 'TopComb.QuaternionAction.negligible_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.negligible_add

#check @TopComb.QuaternionAction.negligible_zero
/--
info: 'TopComb.QuaternionAction.negligible_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.negligible_zero

#check @TopComb.QuaternionAction.negligible_d
/--
info: 'TopComb.QuaternionAction.negligible_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.negligible_d

#check @TopComb.QuaternionAction.negligible_off
/--
info: 'TopComb.QuaternionAction.negligible_off' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.negligible_off

#check @TopComb.QuaternionAction.negligible_sum_of_ne
/--
info: 'TopComb.QuaternionAction.negligible_sum_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.negligible_sum_of_ne

#check @TopComb.QuaternionAction.negligible_act
/--
info: 'TopComb.QuaternionAction.negligible_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.negligible_act

#check @TopComb.QuaternionAction.negligible_step
/--
info: 'TopComb.QuaternionAction.negligible_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.negligible_step

#check @TopComb.QuaternionAction.negligible_restrict
/--
info: 'TopComb.QuaternionAction.negligible_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.negligible_restrict

#check @TopComb.QuaternionAction.Both
/--
info: 'TopComb.QuaternionAction.Both' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Both

#check @TopComb.QuaternionAction.both_vertical
/--
info: 'TopComb.QuaternionAction.both_vertical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.both_vertical

#check @TopComb.QuaternionAction.exists_next
/--
info: 'TopComb.QuaternionAction.exists_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.exists_next

#check @TopComb.QuaternionAction.next_both
/--
info: 'TopComb.QuaternionAction.next_both' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.next_both

#check @TopComb.QuaternionAction.Specialization.PeriodicRing
/--
info: 'TopComb.QuaternionAction.Specialization.PeriodicRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.PeriodicRing

#check @TopComb.QuaternionAction.Specialization.unit_ne
/--
info: 'TopComb.QuaternionAction.Specialization.unit_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.unit_ne

#check @TopComb.QuaternionAction.Specialization.detector
/--
info: 'TopComb.QuaternionAction.Specialization.detector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.detector

#check @TopComb.QuaternionAction.Specialization.evaluation
/--
info: 'TopComb.QuaternionAction.Specialization.evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.evaluation

#check @TopComb.QuaternionAction.Specialization.trivialLift
/--
info: 'TopComb.QuaternionAction.Specialization.trivialLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.trivialLift

#check @TopComb.QuaternionAction.Specialization.FiberLift
/--
info: 'TopComb.QuaternionAction.Specialization.FiberLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.FiberLift

#check @TopComb.QuaternionAction.Specialization.bijective_lift
/--
info: 'TopComb.QuaternionAction.Specialization.bijective_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.bijective_lift

#check @TopComb.QuaternionAction.Specialization.pureSummand
/--
info: 'TopComb.QuaternionAction.Specialization.pureSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.pureSummand

#check @TopComb.QuaternionAction.Specialization.lift_pure
/--
info: 'TopComb.QuaternionAction.Specialization.lift_pure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.lift_pure

#check @TopComb.QuaternionAction.Specialization.lift_ext
/--
info: 'TopComb.QuaternionAction.Specialization.lift_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.lift_ext

#check @TopComb.QuaternionAction.Specialization.contract
/--
info: 'TopComb.QuaternionAction.Specialization.contract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.contract

#check @TopComb.QuaternionAction.Specialization.contract_action
/--
info: 'TopComb.QuaternionAction.Specialization.contract_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.contract_action

#check @TopComb.QuaternionAction.Specialization.contract_eta_action
/--
info: 'TopComb.QuaternionAction.Specialization.contract_eta_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.contract_eta_action

#check @TopComb.QuaternionAction.Specialization.evaluate
/--
info: 'TopComb.QuaternionAction.Specialization.evaluate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.evaluate

#check @TopComb.QuaternionAction.Specialization.fiberToSpecialized
/--
info: 'TopComb.QuaternionAction.Specialization.fiberToSpecialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.fiberToSpecialized

#check @TopComb.QuaternionAction.Specialization.evaluate_apply
/--
info: 'TopComb.QuaternionAction.Specialization.evaluate_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.evaluate_apply

#check @TopComb.QuaternionAction.Specialization.fiberToSpecialized_apply
/--
info: 'TopComb.QuaternionAction.Specialization.fiberToSpecialized_apply' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.fiberToSpecialized_apply

#check @TopComb.QuaternionAction.Specialization.bijective_evaluate
/--
info: 'TopComb.QuaternionAction.Specialization.bijective_evaluate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.bijective_evaluate

#check @TopComb.QuaternionAction.Specialization.fixedEquiv
/--
info: 'TopComb.QuaternionAction.Specialization.fixedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.fixedEquiv

#check @TopComb.QuaternionAction.fixed_dimension
/--
info: 'TopComb.QuaternionAction.fixed_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.fixed_dimension

#check @TopComb.QuaternionAction.empty_dimension
/--
info: 'TopComb.QuaternionAction.empty_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.empty_dimension

#check @TopComb.QuaternionAction.Specialization.gradeCoeff
/--
info: 'TopComb.QuaternionAction.Specialization.gradeCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.gradeCoeff

#check @TopComb.QuaternionAction.Specialization.grade_balance
/--
info: 'TopComb.QuaternionAction.Specialization.grade_balance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.grade_balance

#check @TopComb.QuaternionAction.Specialization.ordinaryGrade
/--
info: 'TopComb.QuaternionAction.Specialization.ordinaryGrade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.ordinaryGrade

#check @TopComb.QuaternionAction.Specialization.ordinaryGrade_apply
/--
info: 'TopComb.QuaternionAction.Specialization.ordinaryGrade_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.ordinaryGrade_apply

#check @TopComb.QuaternionAction.Specialization.specializedGrade
/--
info: 'TopComb.QuaternionAction.Specialization.specializedGrade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.specializedGrade

#check @TopComb.QuaternionAction.Specialization.specializedGrade_apply
/--
info: 'TopComb.QuaternionAction.Specialization.specializedGrade_apply' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.specializedGrade_apply

#check @TopComb.QuaternionAction.Specialization.restrict_graded
/--
info: 'TopComb.QuaternionAction.Specialization.restrict_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.restrict_graded

#check @TopComb.QuaternionAction.Specialization.evaluate_graded
/--
info: 'TopComb.QuaternionAction.Specialization.evaluate_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.evaluate_graded

#check @TopComb.QuaternionAction.Specialization.gradedFixedEquiv
/--
info: 'TopComb.QuaternionAction.Specialization.gradedFixedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.gradedFixedEquiv

#check @TopComb.QuaternionAction.fixedSpace
/--
info: 'TopComb.QuaternionAction.fixedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.fixedSpace

#check @TopComb.QuaternionAction.mem_fixedSpace
/--
info: 'TopComb.QuaternionAction.mem_fixedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.mem_fixedSpace

#check @TopComb.QuaternionAction.singular_set
/--
info: 'TopComb.QuaternionAction.singular_set' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.singular_set

#check @TopComb.QuaternionAction.CentralTaut
/--
info: 'TopComb.QuaternionAction.CentralTaut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.CentralTaut

#check @TopComb.QuaternionAction.quaternion_gap
/--
info: 'TopComb.QuaternionAction.quaternion_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.quaternion_gap

#check @TopComb.QuaternionAction.quaternion_empty
/--
info: 'TopComb.QuaternionAction.quaternion_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.quaternion_empty

#check @TopComb.QuaternionAction.DegreeFour
/--
info: 'TopComb.QuaternionAction.DegreeFour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.DegreeFour

#check @TopComb.QuaternionAction.powers
/--
info: 'TopComb.QuaternionAction.powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.powers

#check @TopComb.QuaternionAction.bot_mem
/--
info: 'TopComb.QuaternionAction.bot_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.bot_mem

#check @TopComb.QuaternionAction.localization
/--
info: 'TopComb.QuaternionAction.localization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.localization

#check @TopComb.QuaternionAction.Q
/--
info: 'TopComb.QuaternionAction.Q' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Q

#check @TopComb.QuaternionAction.qi
/--
info: 'TopComb.QuaternionAction.qi' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.qi

#check @TopComb.QuaternionAction.qj
/--
info: 'TopComb.QuaternionAction.qj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.qj

#check @TopComb.QuaternionAction.qz
/--
info: 'TopComb.QuaternionAction.qz' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.qz

#check @TopComb.QuaternionAction.Column
/--
info: 'TopComb.QuaternionAction.Column' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Column

#check @TopComb.QuaternionAction.Column.next
/--
info: 'TopComb.QuaternionAction.Column.next' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Column.next

#check @TopComb.QuaternionAction.Column.index
/--
info: 'TopComb.QuaternionAction.Column.index' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Column.index

#check @TopComb.QuaternionAction.Column.index_next
/--
info: 'TopComb.QuaternionAction.Column.index_next' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Column.index_next

#check @TopComb.QuaternionAction.Co
/--
info: 'TopComb.QuaternionAction.Co' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Co

#check @TopComb.QuaternionAction.actQ
/--
info: 'TopComb.QuaternionAction.actQ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.actQ

#check @TopComb.QuaternionAction.act_add
/--
info: 'TopComb.QuaternionAction.act_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.act_add

#check @TopComb.QuaternionAction.act_zero
/--
info: 'TopComb.QuaternionAction.act_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.act_zero

#check @TopComb.QuaternionAction.act_d
/--
info: 'TopComb.QuaternionAction.act_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.act_d

#check @TopComb.QuaternionAction.act_one
/--
info: 'TopComb.QuaternionAction.act_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.act_one

#check @TopComb.QuaternionAction.act_mul
/--
info: 'TopComb.QuaternionAction.act_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.act_mul

#check @TopComb.QuaternionAction.twice
/--
info: 'TopComb.QuaternionAction.twice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.twice

#check @TopComb.QuaternionAction.twice_add
/--
info: 'TopComb.QuaternionAction.twice_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.twice_add

#check @TopComb.QuaternionAction.step
/--
info: 'TopComb.QuaternionAction.step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.step

#check @TopComb.QuaternionAction.restrictQ
/--
info: 'TopComb.QuaternionAction.restrictQ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.restrictQ

#check @TopComb.QuaternionAction.horizontal
/--
info: 'TopComb.QuaternionAction.horizontal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.horizontal

#check @TopComb.QuaternionAction.vertical
/--
info: 'TopComb.QuaternionAction.vertical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.vertical

#check @TopComb.QuaternionAction.vertical_horizontal
/--
info: 'TopComb.QuaternionAction.vertical_horizontal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.vertical_horizontal

#check @TopComb.QuaternionAction.vertical_restrict
/--
info: 'TopComb.QuaternionAction.vertical_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.vertical_restrict

#check @TopComb.QuaternionAction.horizontal_zero
/--
info: 'TopComb.QuaternionAction.horizontal_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.horizontal_zero

#check @TopComb.QuaternionAction.operator_identities
/--
info: 'TopComb.QuaternionAction.operator_identities' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.operator_identities

#check @TopComb.QuaternionAction.fixedPairIncl
/--
info: 'TopComb.QuaternionAction.fixedPairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.fixedPairIncl

#check @TopComb.QuaternionAction.relative_localization
/--
info: 'TopComb.QuaternionAction.relative_localization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.relative_localization

#check @TopComb.QuaternionAction.incl
/--
info: 'TopComb.QuaternionAction.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.incl

#check @TopComb.QuaternionAction.res
/--
info: 'TopComb.QuaternionAction.res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.res

#check @TopComb.QuaternionAction.res_zero
/--
info: 'TopComb.QuaternionAction.res_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.res_zero

#check @TopComb.QuaternionAction.res_add
/--
info: 'TopComb.QuaternionAction.res_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.res_add

#check @TopComb.QuaternionAction.res_d
/--
info: 'TopComb.QuaternionAction.res_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.res_d

#check @TopComb.QuaternionAction.res_act
/--
info: 'TopComb.QuaternionAction.res_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.res_act

#check @TopComb.QuaternionAction.resPair
/--
info: 'TopComb.QuaternionAction.resPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.resPair

#check @TopComb.QuaternionAction.resPair_zero
/--
info: 'TopComb.QuaternionAction.resPair_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.resPair_zero

#check @TopComb.QuaternionAction.resPair_vertical
/--
info: 'TopComb.QuaternionAction.resPair_vertical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.resPair_vertical

#check @TopComb.QuaternionAction.resPair_horizontal
/--
info: 'TopComb.QuaternionAction.resPair_horizontal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.resPair_horizontal

#check @TopComb.QuaternionAction.res_restrict
/--
info: 'TopComb.QuaternionAction.res_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.res_restrict

#check @TopComb.QuaternionAction.restrict_zero
/--
info: 'TopComb.QuaternionAction.restrict_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.restrict_zero

#check @TopComb.QuaternionAction.res_surjective
/--
info: 'TopComb.QuaternionAction.res_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.res_surjective

#check @TopComb.QuaternionAction.normalize
/--
info: 'TopComb.QuaternionAction.normalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.normalize

#check @TopComb.QuaternionAction.normalize_pair
/--
info: 'TopComb.QuaternionAction.normalize_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.normalize_pair

#check @TopComb.QuaternionAction.Descent
/--
info: 'TopComb.QuaternionAction.Descent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Descent

#check @TopComb.QuaternionAction.Specialization.BG
/--
info: 'TopComb.QuaternionAction.Specialization.BG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.BG

#check @TopComb.QuaternionAction.Specialization.Coh
/--
info: 'TopComb.QuaternionAction.Specialization.Coh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.Coh

#check @TopComb.QuaternionAction.Specialization.cup
/--
info: 'TopComb.QuaternionAction.Specialization.cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.cup

#check @TopComb.QuaternionAction.Specialization.Evaluation
/--
info: 'TopComb.QuaternionAction.Specialization.Evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.Evaluation

#check @TopComb.QuaternionAction.Specialization.eta_powers
/--
info: 'TopComb.QuaternionAction.Specialization.eta_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.eta_powers

#check @TopComb.QuaternionAction.Specialization.cup_comm
/--
info: 'TopComb.QuaternionAction.Specialization.cup_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.cup_comm

#check @TopComb.QuaternionAction.Specialization.cup_comm_of_even
/--
info: 'TopComb.QuaternionAction.Specialization.cup_comm_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.cup_comm_of_even

#check @TopComb.QuaternionAction.Specialization.Base
/--
info: 'TopComb.QuaternionAction.Specialization.Base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.Base

#check @TopComb.QuaternionAction.Specialization.action
/--
info: 'TopComb.QuaternionAction.Specialization.action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.action

#check @TopComb.QuaternionAction.Specialization.action_one
/--
info: 'TopComb.QuaternionAction.Specialization.action_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.action_one

#check @TopComb.QuaternionAction.Specialization.action_mul
/--
info: 'TopComb.QuaternionAction.Specialization.action_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.action_mul

#check @TopComb.QuaternionAction.Specialization.TotalBorel
/--
info: 'TopComb.QuaternionAction.Specialization.TotalBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.TotalBorel

#check @TopComb.QuaternionAction.Specialization.inclB
/--
info: 'TopComb.QuaternionAction.Specialization.inclB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.inclB

#check @TopComb.QuaternionAction.Specialization.balancing
/--
info: 'TopComb.QuaternionAction.Specialization.balancing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.balancing

#check @TopComb.QuaternionAction.Specialization.Specialized
/--
info: 'TopComb.QuaternionAction.Specialization.Specialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.Specialized

#check @TopComb.QuaternionAction.Specialization.specialize
/--
info: 'TopComb.QuaternionAction.Specialization.specialize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.specialize

#check @TopComb.QuaternionAction.Specialization.specialize_action
/--
info: 'TopComb.QuaternionAction.Specialization.specialize_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.specialize_action

#check @TopComb.QuaternionAction.Specialization.specialize_powers
/--
info: 'TopComb.QuaternionAction.Specialization.specialize_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.specialize_powers

#check @TopComb.QuaternionAction.Specialization.liftSpecialized
/--
info: 'TopComb.QuaternionAction.Specialization.liftSpecialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.liftSpecialized

#check @TopComb.QuaternionAction.Specialization.liftSpecialized_apply
/--
info: 'TopComb.QuaternionAction.Specialization.liftSpecialized_apply' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.liftSpecialized_apply

#check @TopComb.QuaternionAction.Specialization.specialized_ext
/--
info: 'TopComb.QuaternionAction.Specialization.specialized_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.specialized_ext

#check @TopComb.QuaternionAction.Specialization.even_powers
/--
info: 'TopComb.QuaternionAction.Specialization.even_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.even_powers

#check @TopComb.QuaternionAction.Specialization.action_comm
/--
info: 'TopComb.QuaternionAction.Specialization.action_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.action_comm

#check @TopComb.QuaternionAction.Specialization.resF
/--
info: 'TopComb.QuaternionAction.Specialization.resF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.resF

#check @TopComb.QuaternionAction.Specialization.fixedRestriction_action
/--
info: 'TopComb.QuaternionAction.Specialization.fixedRestriction_action' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.fixedRestriction_action

#check @TopComb.QuaternionAction.Specialization.restrictSpecialized
/--
info: 'TopComb.QuaternionAction.Specialization.restrictSpecialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.restrictSpecialized

#check @TopComb.QuaternionAction.Specialization.restrictSpecialized_apply
/--
info: 'TopComb.QuaternionAction.Specialization.restrictSpecialized_apply' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.restrictSpecialized_apply

#check @TopComb.QuaternionAction.Specialization.specialize_of_fixed_eq
/--
info: 'TopComb.QuaternionAction.Specialization.specialize_of_fixed_eq' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.specialize_of_fixed_eq

#check @TopComb.QuaternionAction.Specialization.exists_resF
/--
info: 'TopComb.QuaternionAction.Specialization.exists_resF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.exists_resF

#check @TopComb.QuaternionAction.Specialization.exists_lift_fixed
/--
info: 'TopComb.QuaternionAction.Specialization.exists_lift_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.exists_lift_fixed

#check @TopComb.QuaternionAction.Specialization.liftFixed
/--
info: 'TopComb.QuaternionAction.Specialization.liftFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.liftFixed

#check @TopComb.QuaternionAction.Specialization.liftFixed_apply
/--
info: 'TopComb.QuaternionAction.Specialization.liftFixed_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.liftFixed_apply

#check @TopComb.QuaternionAction.Specialization.liftFixed_action
/--
info: 'TopComb.QuaternionAction.Specialization.liftFixed_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.liftFixed_action

#check @TopComb.QuaternionAction.Specialization.bijective_restrictSpecialized
/--
info: 'TopComb.QuaternionAction.Specialization.bijective_restrictSpecialized' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.Specialization.bijective_restrictSpecialized

#check @TopComb.QuaternionAction.descent_lift
/--
info: 'TopComb.QuaternionAction.descent_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.descent_lift

#check @TopComb.QuaternionAction.four_dvd_gap
/--
info: 'TopComb.QuaternionAction.four_dvd_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.four_dvd_gap

#check @TopComb.QuaternionAction.four_dvd_succ
/--
info: 'TopComb.QuaternionAction.four_dvd_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.four_dvd_succ

#check @TopComb.QuaternionAction.four_dvd_succ_compact
/--
info: 'TopComb.QuaternionAction.four_dvd_succ_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.four_dvd_succ_compact

#check @TopComb.QuaternionAction.step_twice
/--
info: 'TopComb.QuaternionAction.step_twice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.step_twice

#check @TopComb.QuaternionAction.step_closed
/--
info: 'TopComb.QuaternionAction.step_closed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.step_closed

#check @TopComb.QuaternionAction.res_step_zero
/--
info: 'TopComb.QuaternionAction.res_step_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.res_step_zero

#check @TopComb.QuaternionAction.zero_of_negligible
/--
info: 'TopComb.QuaternionAction.zero_of_negligible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.zero_of_negligible

#check @TopComb.QuaternionAction.descent_below
/--
info: 'TopComb.QuaternionAction.descent_below' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.descent_below

#check @TopComb.QuaternionAction.descent_above
/--
info: 'TopComb.QuaternionAction.descent_above' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.descent_above

#check @TopComb.QuaternionAction.exists_descent
/--
info: 'TopComb.QuaternionAction.exists_descent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionAction.exists_descent
