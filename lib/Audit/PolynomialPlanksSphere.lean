module

import TopComb.PolynomialPlanks.SphereEquality

/-! # Axiom audit of the library: maxima and zeros of real polynomials on the sphere

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/PolynomialPlanksSphere.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:2112.05382 (Lemma 2.1, Theorems 1.1 and 1.3).
-/

#check @TopComb.PolynomialPlanks.trigPolySpace

#check @TopComb.PolynomialPlanks.eval_mem_trigPolySpace
/--
info: 'TopComb.PolynomialPlanks.eval_mem_trigPolySpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.eval_mem_trigPolySpace

#check @TopComb.PolynomialPlanks.mul_mem_trigPolySpace
/--
info: 'TopComb.PolynomialPlanks.mul_mem_trigPolySpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.mul_mem_trigPolySpace

#check @TopComb.PolynomialPlanks.eq_zero_of_card_zeros
/--
info: 'TopComb.PolynomialPlanks.eq_zero_of_card_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.eq_zero_of_card_zeros

#check @TopComb.PolynomialPlanks.not_alternating_of_mem_trigPolySpace
/--
info: 'TopComb.PolynomialPlanks.not_alternating_of_mem_trigPolySpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.not_alternating_of_mem_trigPolySpace

#check @TopComb.PolynomialPlanks.cos_le_of_abs_le_one
/--
info: 'TopComb.PolynomialPlanks.cos_le_of_abs_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.cos_le_of_abs_le_one

#check @TopComb.PolynomialPlanks.eq_cos_of_abs_le_one
/--
info: 'TopComb.PolynomialPlanks.eq_cos_of_abs_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.eq_cos_of_abs_le_one

#check @TopComb.PolynomialPlanks.eval_circle_mem_trigPolySpace
/--
info: 'TopComb.PolynomialPlanks.eval_circle_mem_trigPolySpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.eval_circle_mem_trigPolySpace

#check @TopComb.PolynomialPlanks.pi_div_le_angle_of_forall_abs_eval_le
/--
info: 'TopComb.PolynomialPlanks.pi_div_le_angle_of_forall_abs_eval_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.pi_div_le_angle_of_forall_abs_eval_le

#check @TopComb.PolynomialPlanks.exists_forall_pi_div_le_angle
/--
info: 'TopComb.PolynomialPlanks.exists_forall_pi_div_le_angle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_forall_pi_div_le_angle

#check @TopComb.PolynomialPlanks.exists_circle_through_of_angle_eq
/--
info: 'TopComb.PolynomialPlanks.exists_circle_through_of_angle_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_circle_through_of_angle_eq

#check @TopComb.PolynomialPlanks.exists_circle_of_angle_eq
/--
info: 'TopComb.PolynomialPlanks.exists_circle_of_angle_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_circle_of_angle_eq

#check @TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima
/--
info: 'TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima

#check @TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima_plane
/--
info: 'TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_equally_spaced_zeros_maxima_plane
