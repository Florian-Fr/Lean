module

import TopComb.PolynomialPlanks.Bang
import TopComb.PolynomialPlanks.ChebyshevLimit

/-! Zeros of real polynomials and points of the ball, and Bang's plank theorem for the ball.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.PolynomialPlanks.inner_add_sqrt_mul_sqrt_le
/--
info: 'TopComb.PolynomialPlanks.inner_add_sqrt_mul_sqrt_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.inner_add_sqrt_mul_sqrt_le

#check @TopComb.PolynomialPlanks.norm_le_mul_cos_of_eval_eq_zero
/--
info: 'TopComb.PolynomialPlanks.norm_le_mul_cos_of_eval_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.norm_le_mul_cos_of_eval_eq_zero

#check @TopComb.PolynomialPlanks.ballMultiplier_neg
/--
info: 'TopComb.PolynomialPlanks.ballMultiplier_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.ballMultiplier_neg

#check @TopComb.PolynomialPlanks.analyticAt_ballMultiplier
/--
info: 'TopComb.PolynomialPlanks.analyticAt_ballMultiplier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.analyticAt_ballMultiplier

#check @TopComb.PolynomialPlanks.tendsto_prod_ballMultiplier
/--
info: 'TopComb.PolynomialPlanks.tendsto_prod_ballMultiplier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.tendsto_prod_ballMultiplier

#check @TopComb.PolynomialPlanks.exists_isMax_mul_ballMultiplier
/--
info: 'TopComb.PolynomialPlanks.exists_isMax_mul_ballMultiplier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_isMax_mul_ballMultiplier

#check @TopComb.PolynomialPlanks.exists_even_analytic_multiplier
/--
info: 'TopComb.PolynomialPlanks.exists_even_analytic_multiplier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_even_analytic_multiplier

#check @TopComb.PolynomialPlanks.exists_forall_one_div_le_dist
/--
info: 'TopComb.PolynomialPlanks.exists_forall_one_div_le_dist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_forall_one_div_le_dist

#check @TopComb.PolynomialPlanks.two_mul_le_sum_width_of_closedBall_subset
/--
info: 'TopComb.PolynomialPlanks.two_mul_le_sum_width_of_closedBall_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.two_mul_le_sum_width_of_closedBall_subset

#check @TopComb.PolynomialPlanks.two_mul_le_tsum_width_of_closedBall_subset
/--
info: 'TopComb.PolynomialPlanks.two_mul_le_tsum_width_of_closedBall_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.two_mul_le_tsum_width_of_closedBall_subset

#check @TopComb.PolynomialPlanks.two_le_sum_width_of_closedBall_subset
/--
info: 'TopComb.PolynomialPlanks.two_le_sum_width_of_closedBall_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.two_le_sum_width_of_closedBall_subset

#check @TopComb.PolynomialPlanks.tendstoLocallyUniformly_chebyshev_cos
/--
info: 'TopComb.PolynomialPlanks.tendstoLocallyUniformly_chebyshev_cos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.tendstoLocallyUniformly_chebyshev_cos

#check @TopComb.PolynomialPlanks.tendstoLocallyUniformly_chebyshev_sin
/--
info: 'TopComb.PolynomialPlanks.tendstoLocallyUniformly_chebyshev_sin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.tendstoLocallyUniformly_chebyshev_sin

#check @TopComb.PolynomialPlanks.tendstoLocallyUniformly_prod_ballMultiplier
/--
info: 'TopComb.PolynomialPlanks.tendstoLocallyUniformly_prod_ballMultiplier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.tendstoLocallyUniformly_prod_ballMultiplier
